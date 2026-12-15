-- Prove2me | Definitions.hex_4d.hex_2b.Def_NCEntropy28
-- name    : NCEntropy28
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:03:00.431678+00:00
-- url     : https://prove2.me/theorems/4d2b09e2-0817-5813-8039-26674f1334e2
-- title:
--   A single public distribution for deletion and comparison
-- statement:
--   A fixed one-use probability law generates the independent proposal and survival choices at every length. Splitting a report into marked and unmarked positions is reversible when the public choices are retained. The same array experiment therefore supplies both the law before deletion and the surviving report law, with an explicit conditional entropy cost for removing the marked words.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.WordExtension, Noncomputability.SampledBell, Noncomputability.LiftSeed, Noncomputability.NumberSeeds.

import Definitions.hex_12.hex_a8.Def_NCEntropy27

/- Noncomputability.WordExtension -/
section
/-! # The Bell estimate with arbitrary spectator extensions -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

private theorem isometry_entropy {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : QIT.State X) (σ : QIT.State Y)
    (M : Matrix Y X ℂ) (iso : Mᴴ * M = 1) (eq : σ.matrix = M * ρ.matrix * Mᴴ) :
    σ.vonNeumann = ρ.vonNeumann := by
  have poly := QIT.Matrix.charpoly_isometry_conj M ρ.matrix iso
  rw [← eq] at poly
  have roots := QIT.Matrix.roots_re_xlog2_sum_eq_of_X_pow_mul_eq
    (Matrix.charpoly_monic σ.matrix).ne_zero (Matrix.charpoly_monic ρ.matrix).ne_zero poly
  rw [σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues] at roots
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  simpa [QIT.eigenvalueMultiset, Multiset.map_map, Function.comp_def] using roots

/-- A product with a uniform auxiliary register changes entropy by
exactly its log dimension, even after padding on either side. -/
theorem uniform_extension_entropy {Z X : Type} [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] (ρ : QIT.State Z) (A : Type)
    [Fintype A] [DecidableEq A] [Nonempty A] (τ : QIT.State X)
    (aug : AddsUniform ρ A τ) :
    τ.vonNeumann = ρ.vonNeumann + QIT.log2 (Fintype.card A) := by
  obtain ⟨V, W, hv, hw, eq⟩ := aug
  let σ := ρ.prod (QIT.State.maximallyMixed A)
  let η := QIT.POVM.isometryLiftState τ V hv
  have same := isometry_entropy τ η V hv rfl
  have mixed : WithSpectator σ ρ A := by
    refine ⟨inferInstance, Equiv.refl _, 1, by simp, ?_⟩
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  exact same.symm.trans ((isometry_entropy σ η W hw eq).trans (spectator_entropy σ ρ A mixed))

/-- The two marginals needed for subadditivity follow from the reduced
matrix alone. The discarded system may be entangled with either one. -/
theorem extension_branch {m k b n : ℕ} {Y B Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]
    (ρ : QIT.State Z) (A C : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype C] [DecidableEq C] (g : Rows b n → Y) (live : Rows b n → Finset (Slot m k))
    (D : Rows b n → QIT.State B) (extension : WordExtension ρ A C g live D)
    (s : Finset (Slot m k)) (support : ∀ x, live x ⊆ s) (visible : Function.FactorsThrough D g) :
    ∃ d : BellBranch g s ρ.vonNeumann, d.rest =
      QIT.log2 (Fintype.card C) - QIT.log2 (Fintype.card A) +
        ∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ * (D x).vonNeumann := by
  obtain ⟨τ, aug, mix⟩ := extension
  obtain ⟨fresh, kept⟩ := uniform_prod_marginals τ.marginalB
    (fun x => freshWords (live x) b) (fun x => (QIT.Classical.basisState (g x)).prod (D x)) mix
  obtain ⟨μ, nn, one, off, diag⟩ := live_word_distribution live s support
  exact ⟨{ A := A, B := B, C := C
           joint := τ
           entropy := uniform_extension_entropy ρ A τ aug
           μ := μ, nn := nn, mass := one, support := off
           fresh := fresh.trans diag
           R := D
           constant := fun _ _ eq => visible eq
           blocks := uniform_record_blocks _ g D kept }, rfl⟩

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (reportLaw : ∀ h t, ReportsLabel (payloadProjector L w) (readWord (some t) h) (Ψ h t))
    (pure : χ.vonNeumann = 0)
include store reportLaw pure


/-- The Bell block follows from the reduced output matrices. There is
no assumption about the entropy of any conditional output. -/
theorem matched_extension_block {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Z] [DecidableEq Z]
    (E : QIT.Ensemble Ω Z)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (project : law (fun i => (E.probs i : ℝ)) (fun i => (a i).draw) = BellDraw.mass up act sw)
    (publicLaw : r.Public (fun i => (E.probs i : ℝ)) (fun i => (a i).flag) c)
    (u : ℝ) (value : bits (fun i => (E.probs i : ℝ)) + BellPlan.preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (T : Ω → Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Ω → Residual b r.n)
    (state : ∀ i j, PairResidual L w U V' Φ (Ψ ((a i).table.1 j)) χ ((a i).table.1 j)
      (BellDraw.mask (a i).draw j) ((a i).second (r.π j)) (BellDraw.report (a i).draw j)
      (decide (r.π j ∈ BellDraw.switches (a i).draw)) (T i j))
    (prod : ∀ i x y z, (D i x).matrix y z = ∏ j, (T i j (x j)).matrix (y j) (z j))
    (output : ∀ i, WordExtension (E.states i) (BellDraw.Aux r.π (a i).draw)
      (BellDraw.Side r.π (a i).draw) (r.record (a i).flag (a i).table)
      (r.live (a i).flag (c i)) (D i))
    (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    Nonempty (BellBlock m k Δ b p u F E.cqState.vonNeumann) := by
  letI := r.fd
  let q (i) : ℝ := E.probs i
  obtain ⟨d, first, switched, base, full⟩ :=
    BellDraw.before_flags up act sw q (fun i => (a i).draw) project r.π
  have one (i : Ω) :
      ∃ e : BellBranch (r.record (a i).flag (a i).table) (r.slots (a i).flag (c i))
          (E.states i).vonNeumann,
        e.rest + copyBits (copyReports r.π (d.first i) (initialSecond (d.S i)) (a i).table)
          = d.base b i := by
    obtain ⟨visible, balance⟩ := word_balance L w U V' actU actV r Φ Ψ χ store reportLaw pure
      (a i) (T i) (D i) (state i) (prod i)
    obtain ⟨e, rest⟩ := extension_branch _ _ _ _ _ _ (output i)
      (r.slots (a i).flag (c i)) (r.live_subset _ _) visible
    refine ⟨e, ?_⟩
    rw [rest, funext (first i), switched, base]
    exact balance
  choose states cost using one
  refine ⟨{ r := r, small := small, Ω := Ω, Z := Z, E := E
            w := fun i => (a i).flag
            c := c
            h := fun i => (a i).table
            law := publicLaw
            state := states
            preliminary := ?_
            entropy := rfl }⟩
  exact d.preliminary r.valid.even r.e (fun i => (a i).table)
    (fun i => (states i).rest) cost u (by rw [full]; exact value)

end Noncomputability.Graph
end

/- Noncomputability.SampledBell -/
section
/-! # The Bell block for public choices refining the primitive experiment -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw

theorem coarse_flags {b n : ℕ} (a : BellChoice b n) : decided a.coarse = a.flag := by
  simp [decided, BellChoice.coarse, finalFlags, marked, BellDraw.kept, BellChoice.flag]
  rfl

private theorem average_coarse {Ω Z : Type} [Fintype Ω] [Fintype Z] [DecidableEq Z]
    (p : Ω → ℝ) (g : Ω → Z) (q : Z → ℝ) (h : law p g = q) (f : Z → ℝ) :
    (∑ i, p i * f (g i)) = ∑ z, q z * f z := by
  rw [← h]
  unfold law
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (reportLaw : ∀ h t, ReportsLabel (payloadProjector L w) (readWord (some t) h) (Ψ h t))
    (pure : χ.vonNeumann = 0)
include store reportLaw pure


/-- The two public laws in the Bell calculation follow from a single
projection onto the primitive experiment, including the unused coins. -/
theorem sampled_extension_block {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Z] [DecidableEq Z]
    (E : QIT.Ensemble Ω Z)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (t : Fin r.n → ℝ) (P R : Fin r.n → Fin r.n → ℝ)
    (left : Feasible (rawRate p) (p^3) t P) (right : Feasible p (p^3) t R)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (first : ∀ i, r.T.p i = portMass (4/5) (eligibleRate (rawRate p) (t i) (p^3)) (rawRate p) (P i))
    (second : ∀ j, r.T.r j = portMass 0 (eligibleRate p (t j) (p^3)) 0 (R j))
    (product : r.P = r.T.productCoins r.V r.γ)
    (bias : ∀ j ∈ r.V, 0 ≤ r.γ j ∧ r.γ j ≤ 1)
    (drawLaw : law (fun i => (E.probs i : ℝ)) (fun i => ((a i).coarse, c i)) =
      fun z => experimentMass up act sw t P R z.1 * coinMass r.V r.γ z.2)
    (u : ℝ) (value : bits (fun i => (E.probs i : ℝ)) + BellPlan.preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (T : Ω → Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Ω → Residual b r.n)
    (state : ∀ i j, PairResidual L w U V' Φ (Ψ ((a i).table.1 j)) χ ((a i).table.1 j)
      (BellDraw.mask (a i).draw j) ((a i).second (r.π j)) (BellDraw.report (a i).draw j)
      (decide (r.π j ∈ BellDraw.switches (a i).draw)) (T i j))
    (prod : ∀ i x y z, (D i x).matrix y z = ∏ j, (T i j (x j)).matrix (y j) (z j))
    (output : ∀ i, WordExtension (E.states i) (BellDraw.Aux r.π (a i).draw)
      (BellDraw.Side r.π (a i).draw) (r.record (a i).flag (a i).table)
      (r.live (a i).flag (c i)) (D i))
    (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    Nonempty (BellBlock m k Δ b p u F E.cqState.vonNeumann) := by
  letI := r.fd
  obtain ⟨_, _, proj, pub⟩ := experiment_public r up act sw t P R left right
    hu ha hs first second product bias
  have avg := average_coarse _ _ _ drawLaw
  have project : law (fun i => (E.probs i : ℝ)) (fun i => (a i).draw) =
      BellDraw.mass up act sw := by
    rw [← proj]
    funext δ
    have e := avg (fun z => if z.1.1 = δ then 1 else 0)
    simp only [BellChoice.coarse, mul_ite, mul_one, mul_zero] at e
    refine Eq.trans ?_ e
    refine sum_congr rfl fun i _ => ?_
    by_cases h : (a i).draw = δ <;> simp [h]
  have publicLaw : r.Public (fun i => (E.probs i : ℝ)) (fun i => (a i).flag) c := by
    intro f
    rw [← pub f]
    simpa only [coarse_flags] using avg (fun z => f (decided z.1) z.2)
  exact matched_extension_block L w U V' actU actV r Φ Ψ χ store reportLaw pure
    E up act sw a c project publicLaw u value T D state prod output small

end Noncomputability.Graph
end

/- Noncomputability.LiftSeed -/
section
/-! # Reindexing a site's proposals preserves its distribution -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {k n : ℕ}

theorem lift_injective (b : ℕ) (f : Fin k → Fin n) (inj : Function.Injective f) :
    Function.Injective (liftSeed (b := b) f) := by
  have onOption : Function.Injective (Option.map f) := by
    rintro (_|j) (_|j') <;> simp [inj.eq_iff]
  rintro ⟨v,h,m,j⟩ ⟨v',h',m',j'⟩
  simp [liftSeed, onOption.eq_iff]

theorem lift_law (b : ℕ) (f : Fin k → Fin n) (inj : Function.Injective f)
    (θ a u t d : ℝ) (π : Fin k → ℝ) (P : Fin n → ℝ)
    (onImage : ∀ j, P (f j) = π j) (offImage : ∀ j, j ∉ Set.range f → P j = 0) :
    law (seedMass θ a u t d π) (liftSeed (b := b) f) = seedMass θ a u t d P := by
  have total : ∑ j, π j = ∑ j, P j :=
    Fintype.sum_of_injective f inj π P offImage (fun j => (onImage j).symm)
  have same (s : Seed b k) :
      seedMass θ a u t d π s = seedMass θ a u t d P (liftSeed f s) := by
    rcases s with ⟨v,h,m,_|j⟩ <;> cases m <;> simp [seedMass, proposal, liftSeed, total, onImage]
  have outside (s : Seed b n) (hs : s ∉ Set.range (liftSeed f)) :
      seedMass θ a u t d P s = 0 := by
    rcases s with ⟨v,h,m,_|j⟩
    · exact (hs ⟨(v,h,m,none),rfl⟩).elim
    · have hj : j ∉ Set.range f := by
        rintro ⟨i,rfl⟩
        exact hs ⟨(v,h,m,some i),rfl⟩
      simp [seedMass, proposal, offImage j hj]
  funext y
  unfold law
  refine (Fintype.sum_of_injective (liftSeed f) (lift_injective b f inj) _
    (fun s => if s = y then seedMass θ a u t d P s else 0) ?_ ?_).trans (by simp)
  · intro s hs
    simp [outside s hs]
  · intro s
    rw [same]

theorem seed_total (b : ℕ) (θ a u t d : ℝ) (π : Fin k → ℝ) :
    ∑ s : Seed b k, seedMass θ a u t d π s = 1 := by
  letI := hash_nonempty b
  have nz : (Fintype.card (Hash b) : ℝ) ≠ 0 := by positivity
  have norm : ∑ j, proposal (eligibleRate a t d) π j = 1 := by
    rw [Fintype.sum_option]
    simp only [proposal, ← sum_div]
    ring
  simp only [Fintype.sum_prod_type, seedMass, ← mul_sum, norm, Fintype.sum_bool,
    if_true, Bool.false_eq_true, if_false, mul_one, sum_const, card_univ, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_unique,
    BellDraw.modeMass]
  field_simp
  ring

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.NumberSeeds -/
section
/-! # A fixed local proposal alphabet at every blocklength -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest

variable {m k n b Δ : ℕ} {p F : ℝ}

theorem embed_injective (e : Repair.Port m (Fin k) ≃ Fin n) (i : Fin n) :
    Function.Injective (embedAt e i) := by
  intro t u h
  exact congrArg Prod.snd (e.injective h)

theorem number_injective (e : Repair.Port m (Fin k) ≃ Fin n) :
    Function.Injective (numberSeeds (b := b) e) := by
  intro x y h
  funext v t
  have hi := lift_injective b _ (embed_injective e (e (v,t))) (congrFun h (e (v,t)))
  simpa only [e.symm_apply_apply] using hi

private def flatten (e : Repair.Port m (Fin k) ≃ Fin n) :
    (Site m → Seeds b k) ≃ (Fin n → Seed b k) where
  toFun x i := x (e.symm i).1 (e.symm i).2
  invFun y v t := y (e (v,t))
  left_inv x := by funext v t; simp
  right_inv y := by funext i; simp

/-- Reindex the independent local choices first. Each proposal is then
embedded in the ports of its own site. -/
theorem number_law (b : ℕ) (e : Repair.Port m (Fin k) ≃ Fin n)
    (θ a u d : ℝ) (P : Fin k → Fin k → ℝ) (Q : Fin n → Fin n → ℝ)
    (localRates : ∀ j : Repair.Port m (Fin k),
      let f := fun t : Fin k => e (j.1,t)
      (∀ t, Q (e j) (f t) = P j.2 t) ∧ (∀ i, i ∉ Set.range f → Q (e j) i = 0)) :
    law (fun x : Site m → Seeds b k => ∏ v, rowMass θ a u d typeShare P (x v))
      (numberSeeds e) =
    rowMass θ a u d (fun i => typeShare (e.symm i).2) Q := by
  let f (i : Fin n) := seedMass (b := b) θ a u (typeShare (e.symm i).2) d (P (e.symm i).2)
  let g (i : Fin n) := liftSeed (b := b) (embedAt e i)
  have site (i : Fin n) :
      law (f i) (g i) = seedMass θ a u (typeShare (e.symm i).2) d (Q i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    apply lift_law b _ (embed_injective e _)
    · simpa only [embedAt, e.symm_apply_apply] using (localRates j).1
    · have he : embedAt e (e j) = fun t => e (j.1,t) := by funext t; simp [embedAt]
      rw [he]
      exact (localRates j).2
  have mass (x : Site m → Seeds b k) :
      (∏ v, rowMass θ a u d typeShare P (x v)) = ∏ i, f i (flatten e x i) := by
    rw [← e.prod_comp, Fintype.prod_prod_type]
    simp only [f, flatten, Equiv.coe_fn_mk, e.symm_apply_apply, rowMass]
  funext y
  calc
    _ = law (fun z : Fin n → Seed b k => ∏ i, f i (z i)) (fun z i => g i (z i)) y := by
      unfold law
      rw [← (flatten (b := b) e).sum_comp
        (fun z => if (fun i => g i (z i)) = y then ∏ i, f i (z i) else 0)]
      exact sum_congr rfl fun x _ =>
        congrArg (fun a => if numberSeeds e x = y then a else 0) (mass x)
    _ = _ := by rw [array_push f g]; simp only [site, rowMass]

theorem row_total (b : ℕ) (θ a u d : ℝ) (P : Fin k → Fin k → ℝ) :
    ∑ s : Seeds b k, rowMass θ a u d typeShare P s = 1 := by
  apply product_mass (fun i => seedMass θ a u (typeShare i) d (P i))
  exact fun i => seed_total b θ a u (typeShare i) d (P i)

theorem local_total (b : ℕ) (g : OfferGraph k Δ) (γ : Fin k → ℝ) (p : ℝ) :
    ∑ x : LocalTape b k, localMass g γ p x = 1 := by
  have hc := product_mass (checkBit g.S γ) (fun i => by simp [checkBit])
  simp only [localMass, Fintype.sum_prod_type, ← mul_sum, hc, mul_one, row_total]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.SiteRate -/
section
/-! # Rates of the comparison graph at a fixed site -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (g : OfferGraph k Δ) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (edges : r.H = g.H) (sites : r.V = g.S)
include uses edges sites

/-- A candidate at another site has rate zero. At the same site the
numbering preserves both ordinary edges and representative checks. -/
theorem site_rate (q : ℝ) (i j : Repair.Port m (Fin k)) :
    h.rate q (r.e i) (r.e j) = if i.1 = j.1 then g.rate q i.2 j.2 else 0 := by
  have arc : (r.e i,r.e j) ∈ h.H ↔ i.1 = j.1 ∧ (i.2,j.2) ∈ g.H := by
    rw [uses.1, r.copies, edges]
  have rep : r.e i ∈ h.S ↔ i.2 ∈ g.S := by
    rw [uses.2.1, BellPlan.S, sites, representatives]
    constructor
    · intro hi
      obtain ⟨x, hx, he⟩ := mem_image.mp hi
      obtain rfl := r.e.injective he
      exact (mem_product.mp hx).2
    · exact fun hi => mem_image.mpr ⟨i, mem_product.mpr ⟨mem_univ _, hi⟩, rfl⟩
  by_cases same : i.1 = j.1 <;>
    simp only [OfferGraph.rate, arc, rep, r.e.injective.eq_iff, Prod.ext_iff, same,
      true_and, false_and, if_true, if_false]

/-- Both lists at a given port are copies of the corresponding one-site lists. -/
theorem site_rates (q : ℝ) (i : Repair.Port m (Fin k)) :
    let f := fun t : Fin k => r.e (i.1,t)
    (∀ j, h.rate q (r.e i) (f j) = g.rate q i.2 j) ∧
    (∀ j, j ∉ Set.range f → h.rate q (r.e i) j = 0) ∧
    (∀ j, h.rate q (f j) (r.e i) = g.rate q j i.2) ∧
    (∀ j, j ∉ Set.range f → h.rate q j (r.e i) = 0) := by
  intro f
  have outside (j : Fin r.n) (hj : j ∉ Set.range f) : i.1 ≠ (r.e.symm j).1 := by
    intro same
    apply hj
    exact ⟨(r.e.symm j).2, by simp [f, same]⟩
  have rate := site_rate r g h uses edges sites q
  refine ⟨fun j => ?_, fun j hj => ?_, fun j => ?_, fun j hj => ?_⟩
  · exact (rate i (i.1,j)).trans (if_pos rfl)
  · rw [← r.e.apply_symm_apply j, rate, if_neg (outside j hj)]
  · exact (rate (i.1,j) i).trans (if_pos rfl)
  · rw [← r.e.apply_symm_apply j, rate, if_neg (Ne.symm (outside j hj))]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.SiteBits -/
section
/-! # Entropy of independent families and injective record maps -/

namespace Noncomputability.Sampling
open Control Finset

private theorem xlog_mul (a b : ℝ) :
    QIT.xlog2 (a*b) = QIT.xlog2 a * b + a * QIT.xlog2 b := by
  by_cases ha : a = 0
  · simp [ha, QIT.xlog2]
  by_cases hb : b = 0
  · simp [hb, QIT.xlog2]
  simp only [QIT.xlog2, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb),
    QIT.log2, Real.log_mul ha hb]
  ring

/-- Expand one factor at a time without dividing by any of the weights. -/
private theorem xlog_factors {I : Type} [DecidableEq I] (s : Finset I) (a : I → ℝ) :
    QIT.xlog2 (∏ j ∈ s, a j) =
      ∑ i ∈ s, ∏ j ∈ s, if j = i then QIT.xlog2 (a j) else a j := by
  induction s using Finset.induction_on with
  | empty => simp [QIT.xlog2, QIT.log2]
  | @insert i s hi ih =>
    have rest : (∏ j ∈ s, if j = i then QIT.xlog2 (a j) else a j) = ∏ j ∈ s, a j :=
      prod_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)
    rw [prod_insert hi, xlog_mul, ih, sum_insert hi, prod_insert hi, if_pos rfl, rest, mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [prod_insert hi, if_neg (Ne.symm (ne_of_mem_of_not_mem hj hi))]

theorem product_bits {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) :
    bits (fun z : X × Y => p z.1 * q z.2) = bits p + bits q := by
  simp only [bits, Fintype.sum_prod_type, xlog_mul, sum_add_distrib,
    ← mul_sum, ← sum_mul, hp, hq, mul_one, one_mul, neg_add]

theorem indexed_bits {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (p : I → X → ℝ) (h : ∀ i, ∑ x, p i x = 1) :
    bits (fun z : I → X => ∏ i, p i (z i)) = ∑ i, bits (p i) := by
  rw [bits]
  simp_rw [xlog_factors]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  let r (j : I) (x : X) := if j = i then QIT.xlog2 (p j x) else p j x
  change -(∑ z : I → X, ∏ j, r j (z j)) = -(∑ x, QIT.xlog2 (p i x))
  rw [← Fintype.prod_sum r, prod_eq_single_of_mem i (mem_univ _)]
  · simp [r]
  · intro j _ ne
    simp [r, ne, h]

theorem injective_bits {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (f : X → Y) (inj : Function.Injective f) :
    bits (law p f) = bits p := by
  classical
  have fiber (y : Y) : QIT.xlog2 (law p f y) =
      ∑ x, if f x = y then QIT.xlog2 (p x) else 0 := by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      simp [law, inj.eq_iff]
    · have miss (x : X) : f x ≠ y := fun e => hy ⟨x,e⟩
      simp [law, miss, QIT.xlog2]
  unfold bits
  simp_rw [fiber]
  rw [sum_comm]
  simp

end Noncomputability.Sampling
end

/- Noncomputability.KeepBits -/
section
/-! # Entropy of the two survival masks -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical

private def toMask (n : ℕ) : (Fin n → Bool) ≃ Masks n where
  toFun z := univ.filter fun i => z i
  invFun M i := decide (i ∈ M)
  left_inv z := by funext i; simp
  right_inv M := by ext i; simp

theorem keep_bits (n : ℕ) (p : ℝ) :
    bits (keepMass p : Keeps n → ℝ) = 2 * (n:ℝ) * bits (survival (p^3)) := by
  have weight (z : Fin n → Bool) :
      maskMass (1-p^3) (toMask n z) = ∏ i, survival (p^3) (z i) := by
    unfold maskMass
    refine prod_congr rfl fun i _ => ?_
    cases h : z i <;> simp [toMask, h, survival]
  have one : ∑ x, survival (p^3) x = 1 := by
    rw [Fintype.sum_bool]
    simp [survival]
  have norm : ∑ M : Masks n, maskMass (1-p^3) M = 1 := by
    rw [← (toMask n).sum_comp (maskMass (1-p^3))]
    simp_rw [weight]
    rw [← Fintype.prod_sum (fun _ : Fin n => survival (p^3))]
    simp only [one, prod_const_one]
  have ent : bits (maskMass (1-p^3) : Masks n → ℝ) =
      (n:ℝ) * bits (survival (p^3)) := by
    refine Eq.trans ?_ ((indexed_bits (fun _ : Fin n => survival (p^3)) (fun _ => one)).trans (by simp))
    unfold bits
    rw [← (toMask n).sum_comp (fun M => QIT.xlog2 (maskMass (1-p^3) M))]
    simp_rw [weight]
  change bits (fun z : Masks n × Masks n => maskMass (1-p^3) z.1 * maskMass (1-p^3) z.2) = _
  rw [product_bits _ _ norm norm, ent]
  ring

theorem keep_sites (m k : ℕ) (p : ℝ) :
    bits (keepMass p : Keeps ((m+1)*k) → ℝ) =
      (m+1:ℝ) * bits (keepMass p : Keeps k → ℝ) := by
  rw [keep_bits, keep_bits]
  push_cast
  ring

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.LocalTape -/
section
/-! # Public random choices are independent copies of a fixed one-use law -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest

variable {m k n b Δ : ℕ} {p F : ℝ}

theorem tape_injective (e : Repair.Port m (Fin k) ≃ Fin n) :
    Function.Injective (numberTape (b := b) e) := by
  intro x y h
  have l : (fun v => (x v).1) = (fun v => (y v).1) :=
    number_injective e (congrArg Prod.fst h)
  have r : (fun v => (x v).2.1) = (fun v => (y v).2.1) :=
    number_injective e (congrArg (fun z => z.2.1) h)
  funext v
  exact Prod.ext (congrFun l v) (Prod.ext (congrFun r v)
    (funext fun t => congrArg (fun z => z.2.2 (v,t)) h))

private theorem transport {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) {p : X → ℝ} {q : Y → ℝ} (h : ∀ x, p x = q (e x)) :
    law p e = q := by
  funext y
  calc
    _ = ∑ x, if e x = y then q (e x) else 0 := by simp only [law, h]
    _ = _ := (e.sum_comp (fun u => if u = y then q u else 0)).trans (by simp)

private theorem combine {X Y U V : Type} [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq V]
    {p : X → ℝ} {q : Y → ℝ} {r : U → ℝ} {s : V → ℝ} {f : X → U} {g : Y → V}
    (h : law p f = r) (t : law q g = s) :
    law (fun x : X × Y => p x.1 * q x.2) (fun x => (f x.1,g x.2)) =
      fun y => r y.1 * s y.2 := by
  rw [pair_push p q f g, h, t]

private theorem chain {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {p : X → ℝ} {q : Y → ℝ} {r : Z → ℝ}
    {f : X → Y} {g : Y → Z} (e : law p f = q) (h : law q g = r) :
    law p (g ∘ f) = r := by
  rw [← h, ← e, law_then]
  rfl

private def organize : (Site m → LocalTape b k) ≃
    (Site m → Seeds b k) × (Site m → Seeds b k) × Coins m k where
  toFun x := (fun v => (x v).1,fun v => (x v).2.1,fun j => (x j.1).2.2 j.2)
  invFun y v := (y.1 v,y.2.1 v,fun t => y.2.2 (v,t))
  left_inv _ := rfl
  right_inv _ := rfl

theorem tape_law (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S) :
    law (fun x : Site m → LocalTape b k => ∏ v, localMass g r.γ p (x v))
      (numberTape r.e) = tapeMass r h := by
  have rates := site_rates r g h uses edges sites (p^5)
  have l := number_law b r.e (4/5) (rawRate p) (rawRate p) (p^3)
    (g.rate (p^5)) (h.rate (p^5)) (fun j => ⟨(rates j).1,(rates j).2.1⟩)
  have s := number_law b r.e 0 p 0 (p^3)
    (fun j i => g.rate (p^5) i j) (fun j i => h.rate (p^5) i j) (fun j => (rates j).2.2)
  have c := transport (Equiv.refl (Coins m k)) (p := coinMass r.V r.γ)
    (q := coinMass r.V r.γ) (fun _ => rfl)
  refine chain (transport organize ?_) (combine l (combine s c))
  intro x
  simp only [localMass, prod_mul_distrib, coinMass, Fintype.prod_prod_type, coinWeight,
    checkBit, sites, organize, Equiv.coe_fn_mk]

theorem tape_entropy (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S) :
    bits (tapeMass r h) + bits (keepMass p : Keeps r.n → ℝ) =
      (m+1:ℝ) * (bits (localMass g r.γ p : LocalTape b k → ℝ) + bits (keepMass p : Keeps k → ℝ)) := by
  have card : r.n = (m+1)*k := by
    simpa [Repair.Port, Site] using (Fintype.card_congr r.e).symm
  have keys : bits (keepMass p : Keeps r.n → ℝ) =
      (m+1:ℝ) * bits (keepMass p : Keeps k → ℝ) :=
    (congrArg (fun n => bits (keepMass p : Keeps n → ℝ)) card).trans (keep_sites m k p)
  rw [← tape_law r g h uses edges sites, injective_bits _ _ (tape_injective r.e), keys, mul_add]
  congr 1
  have hbits := indexed_bits (fun _ : Site m => (localMass g r.γ p : LocalTape b k → ℝ))
    (fun _ => local_total b g r.γ p)
  simpa [Site] using hbits

theorem local_source (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (q : Arrays b r.n → ℝ) :
    law (fun z : Arrays b r.n × (Site m → LocalTape b k) =>
        q z.1 * ∏ v, localMass g r.γ p (z.2 v))
      (fun z => pack (z.1,numberTape r.e z.2)) = sourceMass r h q := by
  let e : Arrays b r.n × Tape m k b r.n ≃ Source m k b r.n :=
    { toFun := pack
      invFun := fun x => (x.1.1,x.1.2.1,x.1.2.2,x.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have a := transport (Equiv.refl (Arrays b r.n)) (p := q) (q := q) (fun _ => rfl)
  refine chain (combine a (tape_law r g h uses edges sites)) (transport e ?_)
  intro z
  simp only [tapeMass, sourceMass, e, Equiv.coe_fn_mk, pack, planLaw, mul_assoc]
  rfl

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.LocalNonneg -/
section
/-! # Nonnegative weights for every one-site public choice -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem row_nonneg {b k : ℕ} {θ a u d : ℝ} {t : Fin k → ℝ}
    {P : Fin k → Fin k → ℝ} (ok : Feasible a d t P)
    (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hu : 0 ≤ u) (total : θ+a+u ≤ 1) (s : Seeds b k) :
    0 ≤ rowMass θ a u d t P s := by
  have mode (v : Mode) : 0 ≤ BellDraw.modeMass θ a u v := by
    rcases v with (_ | (_ | _)) | ⟨⟩ <;> simp [BellDraw.modeMass] <;> linarith
  refine prod_nonneg fun i _ => ?_
  have mark : 0 ≤ (if (s i).2.2.1 then t i else 1-t i) := by
    split
    · exact (ok.mark i).1
    · exact sub_nonneg.mpr (ok.mark i).2
  have weight (j : Option (Fin k)) : 0 ≤ proposal (eligibleRate a (t i) d) (P i) j := by
    cases j with
    | none => exact sub_nonneg.mpr ((div_le_one (ok.pos i)).mpr (ok.budget i))
    | some j => exact div_nonneg (ok.nn i j) (ok.pos i).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (mode _) (by positivity)) mark) (weight _)

/-- Feasibility leaves nonnegative mass for abstention at each port.
Only the coin biases on the representatives enter the product. -/
theorem local_nonneg {k Δ : ℕ} (b : ℕ) (g : OfferGraph k Δ) (γ : Fin k → ℝ) (p : ℝ)
    (bias : ∀ i ∈ g.S, 0 ≤ γ i ∧ γ i ≤ 1) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) (x : LocalTape b k) :
    0 ≤ localMass g γ p x := by
  obtain ⟨left, right⟩ := g.feasible p typeShare hp adm (OfferGraph.mark_range id)
  have low := hp.1.le
  have high := hp.2
  have ha : 0 ≤ rawRate p := by unfold rawRate; positivity
  have total : 4/5 + rawRate p + rawRate p ≤ 1 := by
    norm_num [rawRate]
    linarith
  have coin (i : Fin k) (z : Bool) : 0 ≤ checkBit g.S γ i z := by
    by_cases hi : i ∈ g.S
    · cases z
      · exact sub_nonneg.mpr (by simpa only [if_pos hi] using (bias i hi).2)
      · simpa [checkBit, hi] using (bias i hi).1
    · cases z <;> simp [checkBit, hi]
  exact mul_nonneg (row_nonneg left (by norm_num) ha ha total x.1)
    (mul_nonneg (row_nonneg right le_rfl low le_rfl (by linarith) x.2.1)
      (prod_nonneg fun i _ => coin i _))

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FlagObservation -/
section
/-! # Observation probabilities and entropy with a public flag -/

namespace Noncomputability.Sampling
open Finset ReferencePurity

variable {F A B : Type} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E : QIT.Ensemble F (A × B))

theorem flagged_blocks (f g : F) (a a' : A) :
    block (flaggedOutput E).matrix (f,a) (g,a') =
      if f = g then (E.probs f : ℝ) • block (E.states f).matrix a a' else 0 := by
  ext i j : 1
  change QIT.Classical.block E.cqState.matrix f g (a,i) (a',j) = _
  by_cases h : f = g
  · subst g
    rw [QIT.Classical.cqState_block_self, if_pos rfl]
    rfl
  · rw [QIT.Classical.cqState_block_ne E h, if_neg h]
    rfl

theorem flagged_diagonal
    (diag : ∀ f i j, i ≠ j → block (E.states f).matrix i j = 0) :
    ∀ i j, i ≠ j → block (flaggedOutput E).matrix i j = 0 := by
  rintro ⟨f,a⟩ ⟨g,b⟩ ne
  rw [flagged_blocks]
  by_cases h : f = g
  · subst g
    have ab : a ≠ b := fun eq => ne (Prod.ext rfl eq)
    rw [if_pos rfl, diag f a b ab, smul_zero]
  · exact if_neg h

theorem flagged_entropy :
    (flaggedOutput E).vonNeumann = Control.bits (fun f => (E.probs f : ℝ)) +
      ∑ f, (E.probs f : ℝ) * (E.states f).vonNeumann := by
  rw [flaggedOutput, QIT.State.vonNeumann_reindex]
  exact QIT.cqState_vonNeumann E

theorem flagged_observation {Z : Type} [Fintype Z] [DecidableEq Z]
    (Γ : QIT.Channel B Z) (f : F) (a : A) (z : Z) :
    observationLaw Γ (flaggedOutput E) ((f,a),z) =
      (E.probs f : ℝ) * observationLaw Γ (E.states f) (a,z) := by
  have entry {I : Type} [Fintype I] [DecidableEq I] (ρ : QIT.State (I × B)) (i : I) :
      observationLaw Γ ρ (i,z) = (Γ.map (block ρ.matrix i i) z z).re :=
    congrArg Complex.re (QIT.MatrixMap.kron_idChannel_left_apply_slice Γ.map ρ.matrix (i,z) (i,z))
  have scale (M : QIT.CMatrix B) : (E.probs f : ℝ) • M = ((E.probs f : ℝ) : ℂ) • M := by
    ext i j : 1
    rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [entry, entry, flagged_blocks, if_pos rfl, scale, map_smul, Matrix.smul_apply,
    smul_eq_mul, Complex.re_ofReal_mul]

end Noncomputability.Sampling
end

/- Noncomputability.FlagChoice -/
section
/-! # Entropy and joint law for random record maps -/

namespace Noncomputability.Sampling
open Finset ReferencePurity Control

variable {F A B : Type} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (p : F → ℝ) (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (f : F → A → A) (ρ : QIT.State (A × B))

theorem choice_diagonal :
    ∀ i j, i ≠ j → block (choiceOutput p nn one f ρ).matrix i j = 0 := by
  apply flagged_diagonal
  intro t i j ne
  change block (encodeRecord (f t) ρ).matrix i j = 0
  rw [encode_blocks, if_neg ne]

theorem choice_entropy :
    (choiceOutput p nn one f ρ).vonNeumann =
      Control.bits p + ∑ i, p i * (encodeRecord (f i) ρ).vonNeumann := by
  exact flagged_entropy (choiceEnsemble p nn one f ρ)

theorem choice_law {Z : Type} [Fintype Z] [DecidableEq Z] (Γ : QIT.Channel B Z) :
    observationLaw Γ (choiceOutput p nn one f ρ) =
      law (fun z : F × A × Z => p z.1 * observationLaw Γ ρ z.2)
        (fun z => ((z.1,f z.1 z.2.1),z.2.2)) := by
  funext x
  rcases x with ⟨⟨i,a⟩,z⟩
  rw [choiceOutput, flagged_observation]
  change p i * observationLaw Γ (encodeRecord (f i) ρ) (a,z) = _
  rw [observation_push]
  unfold law
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp only [Prod.mk.injEq, true_and, mul_sum, mul_ite, mul_zero]
  · intro j _ ne
    simp [ne]

end Noncomputability.Sampling
end

/- Noncomputability.SplitLabels -/
section
/-! # Keeping the public label and preparing a fresh state -/

namespace Noncomputability.Sampling
open Finset ReferencePurity
open scoped Matrix Kronecker

variable {A B V K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

private theorem split_diagonal_block (v : A → V) (k : A → K) (ρ : QIT.State (A × B)) (t : V) :
    block (splitOutput v k ρ).matrix t t =
      ∑ a, if v a = t then (QIT.Classical.basisState (k a)).matrix ⊗ₖ block ρ.matrix a a else 0 := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  change (encodeRecord (fun a => (v a,k a)) ρ).matrix ((t,i),x) ((t,j),y) = _
  rw [encodeRecord, prepare_blocks, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : v a = t
  · rw [if_pos h]
    simp only [Matrix.kroneckerMap_apply, QIT.Classical.basisState_matrix,
      Matrix.single_apply, Prod.mk.injEq, h, true_and]
  · simp [Matrix.kroneckerMap_apply, QIT.Classical.basisState_matrix, h]

theorem split_kept (v : A → V) (k : A → K) (ρ : QIT.State (A × B)) :
    (splitOutput v k ρ).marginalB = encodeRecord k ρ := by
  apply QIT.State.ext
  have trace (σ : QIT.State (V × K × B)) : σ.marginalB.matrix = ∑ i, block σ.matrix i i := by
    ext i j : 1
    rw [Matrix.sum_apply]
    rfl
  rw [trace, encodeRecord, prepare_blocks]
  simp_rw [split_diagonal_block]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp

theorem split_prepare {F : Type} [Fintype F] [DecidableEq F]
    (v : A → V) (k : A → K) (W : V → QIT.State F) (ρ : QIT.State (A × B)) :
    (((QIT.Channel.prepare W).prod (QIT.Channel.idChannel (K × B))).applyState (splitOutput v k ρ)) =
      prepareOutput v k W ρ := by
  apply QIT.State.ext
  rw [prepare_blocks, prepareOutput, QIT.State.reindex_matrix, prepare_blocks]
  simp_rw [split_diagonal_block]
  ext ⟨r,i,x⟩ ⟨s,j,y⟩ : 1
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (v a) (mem_univ _)]
  · rw [if_pos rfl]
    change (W (v a)).matrix r s * ((QIT.Classical.basisState (k a)).matrix i j *
      block ρ.matrix a a x y) = (W (v a)).matrix r s *
        (QIT.Classical.basisState (k a)).matrix i j * block ρ.matrix a a x y
    exact (mul_assoc _ _ _).symm
  · intro u _ hu
    rw [if_neg (Ne.symm hu), Matrix.zero_apply, mul_zero]

end Noncomputability.Sampling
end

/- Noncomputability.SplitRelabel -/
section
/-! # Relabelling the erased part of a split report -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Matrix Kronecker

variable {A B V K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

theorem split_relabel (v : A → V) (k : A → K) (ρ : QIT.State (A × B)) (f : V → V) (g : A → A)
    (hv : ∀ a, f (v a) = v (g a)) (hk : ∀ a, k (g a) = k a) :
    encodeRecord f (splitOutput v k ρ) = splitOutput v k (encodeRecord g ρ) := by
  refine (split_prepare v k (fun t => QIT.Classical.basisState (f t)) ρ).trans ?_
  unfold prepareOutput splitOutput
  apply congrArg (fun σ : QIT.State ((V × K) × B) => σ.reindex (Equiv.prodAssoc V K B))
  apply QIT.State.ext
  rw [prepare_blocks, encodeRecord, prepare_blocks]
  simp only [encode_blocks, ↓reduceIte]
  ext ⟨⟨i,c⟩,x⟩ ⟨⟨j,d⟩,y⟩ : 1
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (g a) (mem_univ _)]
  · rw [if_pos rfl, hv, hk]
    simp only [QIT.Classical.basisState_prod_matrix_apply, QIT.Classical.basisState_matrix,
      Matrix.single_apply, Prod.mk.injEq]
    by_cases u : v (g a) = i
    · subst i
      by_cases w : v (g a) = j
      · subst j
        simp
      · simp [w]
    · simp [u]
  · intro b _ ne
    rw [if_neg (Ne.symm ne), Matrix.zero_apply, mul_zero]

theorem split_diagonal (v : A → V) (k : A → K) (ρ : QIT.State (A × B)) :
    ∀ i j, i ≠ j → block (splitOutput v k ρ).matrix i j = 0 := by
  intro i j ne
  ext ⟨x,u⟩ ⟨y,w⟩ : 1
  change block (encodeRecord (fun a => (v a,k a)) ρ).matrix (i,x) (j,y) u w = 0
  rw [encode_blocks, if_neg (fun h => ne (congrArg Prod.fst h)), Matrix.zero_apply]

theorem split_readout {Z : Type} [Fintype Z] [DecidableEq Z]
    (v : A → V) (k : A → K) (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) :
    ∃ Φ : QIT.Channel (K × B) Z, observationLaw Φ (splitOutput v k ρ) =
      law (observationLaw Γ ρ) (fun i => (v i.1,i.2)) := by
  obtain ⟨Φ, eq⟩ := split_observed v k Γ ρ Prod.snd
  refine ⟨Φ, ?_⟩
  funext i
  rw [observationLaw, eq, Matrix.diagonal_apply_eq, Complex.ofReal_re]

end Noncomputability.Sampling
end

/- Noncomputability.MarkSplit -/
section
/-! # Reversible splitting at marked positions -/

namespace Noncomputability.Sampling
open Control Survival Sharing Switching Pivot Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

/-- The discarded full words and the surviving record determine the
entire input, including any unused entries of the report. -/
theorem mark_injective (I J : Masks n) :
    Function.Injective (fun a : Survivors b n => (dropPair I J a, savePair I J a)) := by
  let restore (p : Arrays b n × Survivors b n) : Survivors b n :=
    (p.2.1, p.2.2.1,
      (fun i => (if i ∈ p.2.1.2 \ I then p.1.2 i else (p.2.2.2.1 i).1, (p.2.2.2.1 i).2)),
      (fun i => (if i ∈ p.2.2.1.2 \ J then p.1.1 i else (p.2.2.2.2 i).1, (p.2.2.2.2 i).2)))
  refine Function.LeftInverse.injective (g := restore) ?_
  intro a
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext i
    by_cases hi : i ∈ a.1.2 \ I <;>
      simp only [restore, savePair, dropPair, clear, PortRule.full, retain, hi, if_true,
        if_false, Prod.mk.eta]
  · funext i
    by_cases hi : i ∈ a.2.1.2 \ J <;>
      simp only [restore, savePair, dropPair, clear, PortRule.full, retain, hi, if_true,
        if_false, Prod.mk.eta]

/-- The auxiliary shift is supported outside the marked set. -/
theorem mark_fill (I J : Masks n) (a : Survivors b n) (z : Rows b n) :
    dropPair I J (fillPair a z) = dropPair I J a ∧
      savePair I J (fillPair a z) = fillPair (savePair I J a) z := by
  constructor
  · refine Prod.ext rfl ?_
    funext i
    by_cases hi : i ∈ a.1.2 <;>
      simp [fillPair, dropPair, PortRule.shiftIn, PortRule.full, retain, hi]
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext i
    by_cases hi : i ∈ a.1.2 <;> simp [fillPair, savePair, PortRule.shiftIn, clear, hi]

private theorem marked_report (I : Masks n) (x : Rows b n) (s : Marks b n) :
    let D := markPlan s
    let r := message D.1 x
    retain (fun i => (r i).1) (D.2 \ I) = retain x (D.2 \ I) ∧
      clear (D.2 \ I) r = kept D I x := by
  intro D r
  have raw (i) (hi : i ∈ D.2) : (D.1 i).1 = some true := by
    have hit := (mem_filter.mp hi).2
    simp only [isMarked, Bool.and_eq_true, beq_iff_eq] at hit
    exact hit.1
  constructor
  · funext i
    by_cases hi : i ∈ D.2 \ I
    · simp only [retain, if_pos hi, r, message, raw i (mem_sdiff.mp hi).1, if_true]
    · simp only [retain, if_neg hi]
  · funext i
    by_cases hi : i ∈ D.2 ∧ i ∉ I
    · simp [clear, kept, r, message, surviving, hi, raw i hi.1]
    · simp [clear, kept, r, message, surviving, hi]

/-- On a marked plan, exactly the deleted slots supply the erased array. -/
theorem mark_raw (I J : Masks n) (x : Arrays b n) (s t : Marks b n) :
    dropPair I J (rawPair x s t) = erased (markPlan s) (markPlan t) I J x ∧
      savePair I J (rawPair x s t) = remaining (markPlan s) (markPlan t) I J x := by
  have left := marked_report I x.1 s
  have right := marked_report J x.2 t
  exact ⟨Prod.ext right.1 left.1, Prod.ext rfl (Prod.ext rfl (Prod.ext left.2 right.2))⟩

end Noncomputability.Sampling
end

/- Noncomputability.RateLaw -/
section
/-! # Independent masks at a prescribed rate -/

namespace Noncomputability.Sampling
open Finset

variable (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
include hp hp1

theorem mask_law :
    (∀ S : Masks n, 0 ≤ maskMass p S) ∧ (∑ S : Masks n, maskMass p S) = 1 ∧
    ∀ i : Fin n, (∑ S : Masks n, if i ∈ S then maskMass p S else 0) = p := by
  obtain ⟨w,hw⟩ := Switching.independent_law n p hp hp1
  have eq : w.mass = (maskMass p : Masks n → ℝ) := funext hw
  rw [← eq]
  exact ⟨w.nonneg, w.one, w.marginal⟩

theorem mask_width :
    (∑ S : Masks n, maskMass p S * (S.card : ℝ)) = p*n := by
  calc
    _ = ∑ S : Masks n, ∑ i : Fin n, if i ∈ S then maskMass p S else 0 := by
      refine sum_congr rfl fun S _ => ?_
      simp [mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp [(mask_law n p hp hp1).2.2, mul_comm]

end Noncomputability.Sampling
end

/- Noncomputability.MarkedLoss -/
section
/-! # Exact entropy loss when marked words are removed -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- For each pair of masks the removed and saved registers jointly
determine the original record. Discarding the removed register therefore
costs the difference between the initial and surviving entropies. -/
theorem marked_loss {b n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ρ : QIT.State (Survivors b n × B))
    (diag : ∀ i j, i ≠ j → ReferencePurity.block ρ.matrix i j = 0) :
    quantumLoss p (fun I J => splitOutput (dropPair I J) (savePair I J) ρ) =
      ρ.vonNeumann - ∑ I, maskMass (1-p^3) I *
        ∑ J, maskMass (1-p^3) J * (encodeRecord (savePair I J) ρ).vonNeumann := by
  have one := (mask_law n (1-p^3) (sub_nonneg.mpr (pow_le_one₀ hp hp1))
    (sub_le_self _ (by positivity))).2.1
  have loss (I J : Masks n) :
      (splitOutput (dropPair I J) (savePair I J) ρ).conditionalEntropy =
        ρ.vonNeumann - (encodeRecord (savePair I J) ρ).vonNeumann := by
    rw [QIT.State.conditionalEntropy_eq,
      split_entropy _ _ _ (mark_injective (b := b) I J) diag, split_kept]
  simp only [quantumLoss, loss, mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]

end Noncomputability.Sampling
end

/- Noncomputability.DrawState -/
section
/-! # Exact entropy cost of both public survival masks -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k b n : ℕ} {B : Type} [Fintype B] [DecidableEq B]

theorem keep_valid (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (∀ K : Keeps n, 0 ≤ keepMass p K) ∧ ∑ K : Keeps n, keepMass p K = 1 := by
  obtain ⟨nn,one,_⟩ := mask_law n (1-p^3)
    (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)) (sub_le_self _ (pow_nonneg hp.1 _))
  refine ⟨fun K => mul_nonneg (nn K.1) (nn K.2), ?_⟩
  simp only [keepMass, Fintype.sum_prod_type, ← mul_sum, one, mul_one]

private theorem prior_injective :
    Function.Injective (fun a : Record m k b n => (prior a,a.1)) := by
  intro a b e
  exact Prod.ext (congrArg Prod.snd e) (congrArg (fun x => x.1.2.2) e)

private theorem public_injective :
    Function.Injective (fun z : Keeps n × Record m k b n => (publicPart z,sidePart z)) := by
  intro a b e
  exact Prod.ext (congrArg (fun x => x.2.1) e)
    (Prod.ext (congrArg (fun x => x.2.2) e) (congrArg (fun x => x.1.2.2.2) e))

theorem start_entropy (σ : QIT.State (Record m k b n × B))
    (diag : ∀ i j, i ≠ j → ReferencePurity.block σ.matrix i j = 0) :
    (startState σ).vonNeumann = σ.vonNeumann := by
  exact split_entropy prior Prod.fst σ prior_injective diag

theorem saved_entropy (σ : QIT.State (Record m k b n × B)) (K : Keeps n) :
    (encodeRecord (savePair K.1 K.2) (startState σ)).vonNeumann =
      (encodeRecord (saved K) σ).vonNeumann := by
  unfold startState
  rw [split_relabel prior Prod.fst σ _ (saved K) (fun _ => rfl) (fun _ => rfl)]
  apply split_entropy _ _ _ prior_injective
  intro i j ne
  rw [encode_blocks, if_neg ne]

/-- After deletion, the surviving symbols and the original public
choices can be recovered from the two parts of the split. -/
theorem compare_average (p : ℝ) (nn : ∀ K : Keeps n, 0 ≤ keepMass p K)
    (one : ∑ K : Keeps n, keepMass p K = 1) (σ : QIT.State (Record m k b n × B)) :
    (compareState p nn one σ).vonNeumann =
      (∑ I, maskMass (1-p^3) I * ∑ J, maskMass (1-p^3) J *
        (encodeRecord (savePair I J) (startState σ)).vonNeumann) +
      bits (keepMass p : Keeps n → ℝ) := by
  unfold compareState
  rw [split_entropy _ _ _ public_injective (choice_diagonal _ _ _ _ _), choice_entropy,
    Fintype.sum_prod_type, add_comm]
  congr 1
  refine sum_congr rfl fun I _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [saved_entropy σ (I,J), keepMass, mul_assoc]

theorem compare_entropy (p : ℝ) (nn : ∀ K : Keeps n, 0 ≤ keepMass p K)
    (one : ∑ K : Keeps n, keepMass p K = 1) (σ : QIT.State (Record m k b n × B))
    (hp : p ∈ Set.Icc (0:ℝ) 1) (diag : ∀ i j, i ≠ j → ReferencePurity.block σ.matrix i j = 0) :
    (compareState p nn one σ).vonNeumann =
      σ.vonNeumann + bits (keepMass p : Keeps n → ℝ) -
        quantumLoss p (fun I J => splitOutput (dropPair I J) (savePair I J) (startState σ)) := by
  rw [compare_average, marked_loss p hp.1 hp.2 (startState σ) (split_diagonal prior Prod.fst σ),
    start_entropy σ diag]
  abel

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.OfferSeed -/
section
/-! # Both one-site laws from the same independent draws -/

namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

theorem seed_mark_law (θ a u t d : ℝ) (π : Fin n → ℝ) :
    law (seedMass θ a u t d π) (seedMark (b := b)) = markMass θ a u t := by
  have norm : ∑ j, proposal (eligibleRate a t d) π j = 1 := by
    rw [Fintype.sum_option]
    simp only [proposal, ← sum_div]
    ring
  funext x
  rcases x with ⟨⟨w,h⟩,m⟩
  unfold law
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
  rcases w with _|(_|_) <;> cases m <;>
    simp [Fintype.sum_prod_type, seedMark, seedMass, modeMass, markMass,
      div_eq_mul_inv, ← mul_sum, norm] <;> ring_nf

theorem seed_port_law (θ a u t d : ℝ) (π : Fin n → ℝ)
    (pos : 0 < eligibleRate a t d) :
    law (fun x : Seed b n × Bool => seedMass θ a u t d π x.1 * survival d x.2)
      (fun x => (seedPort x.1 x.2, x.1.2.1)) =
    fun z => portMass θ (eligibleRate a t d) u π z.1 * (Fintype.card (Hash b) : ℝ)⁻¹ := by
  funext ⟨w,h⟩
  -- Fix the hash first. What remains is the decision experiment.
  let e : (Hash b × Mode × Decision n) ≃ Seed b n × Bool :=
    ⟨fun ⟨g,v,m,k,j⟩ => ((v,g,m,j),k), fun ⟨⟨v,g,m,j⟩,k⟩ => (g,v,m,k,j),
      fun _ => rfl, fun _ => rfl⟩
  unfold law
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_eq_single_of_mem h (mem_univ _)]
  · let f : Noncomputability.Sampling.Nomination.Port n → ℝ := fun v => if v = w then 1 else 0
    have mean := decision_mean θ a u t d π pos f
    have rhs : (∑ v, portMass θ (eligibleRate a t d) u π v * f v) =
        portMass θ (eligibleRate a t d) u π w := by simp [f]
    rw [rhs] at mean
    rw [← mean, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun ⟨m,k,j⟩ _ => ?_
    by_cases eq : decision v (m,k,j) = w <;>
      simp [e, seedPort, seedMass, survival, decisionMass, f, eq]
    ac_rfl
  · intro g _ hg
    simp [e, hg]

end Noncomputability.Sampling.Pivot.BellDraw
end

/- Noncomputability.RowDraw -/
section
/-! # Row distributions before and after deletion -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n k : ℕ}

theorem row_marks (b : ℕ) (θ a u d : ℝ) (τ : Fin n → Fin k) (P : Fin n → Fin n → ℝ) :
    law (rowMass θ a u d (typeShare ∘ τ) P) (marks (b := b)) = markLaw τ θ a u := by
  simpa only [rowMass, marks, markLaw, Function.comp_apply, seed_mark_law] using!
    array_push (fun i => seedMass (b := b) θ a u (typeShare (τ i)) d (P i))
      (fun _ => seedMark)

theorem row_ports (b : ℕ) (θ a u d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (pos : ∀ i, 0 < eligibleRate a (t i) d) :
    law (fun z : Seeds b n × Masks n => rowMass θ a u d t P z.1 * maskMass (1-d) z.2)
      portHash = rowPorts θ a u d t P := by
  let p (i : Fin n) := seedMass (b := b) θ a u (t i) d (P i)
  let q (i : Fin n) (x : Seed b n × Bool) := p i x.1 * survival d x.2
  let f (x : Seed b n × Bool) := (seedPort x.1 x.2, x.1.2.1)
  let split (y : Fin n → Noncomputability.Sampling.Nomination.Port n × Hash b) := (fun i => (y i).1, fun i => (y i).2)
  let r (i : Fin n) := portMass θ (eligibleRate a (t i) d) u (P i)
  let c := (Fintype.card (Hash b) : ℝ)⁻¹
  have localLaw (i : Fin n) : law (q i) f = fun z => r i z.1 * c :=
    seed_port_law θ a u (t i) d (P i) (pos i)
  have joint := array_push q (fun _ => f)
  simp_rw [localLaw] at joint
  let attach (z : Seeds b n × Masks n) (i : Fin n) := (z.1 i, decide (i ∈ z.2))
  let mass (z : Seeds b n × Masks n) := rowMass θ a u d t P z.1 * maskMass (1-d) z.2
  have attached : law mass attach = fun y => ∏ i, q i (y i) := mask_push p d
  change law mass (fun z => split (fun i => f (attach z i))) = _
  rw [← law_then mass attach (fun y => split (fun i => f (y i))), attached,
    ← law_then _ (fun (y : Fin n → Seed b n × Bool) i => f (y i)) split, joint]
  have sep := unzip_push r (fun _ (_ : Hash b) => c)
  unfold rowPorts
  simpa only [split, r, c, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, inv_pow] using sep

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ReportDraw -/
section
/-! # Reports before and after the public survival masks -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k b n : ℕ}

private theorem retained (s : Seeds b n) (i : Fin n) (hi : i ∈ held s) :
    i ∉ (markPlan (marks s)).2 ∧ ((markPlan (marks s)).1 i).1 = some true ∧
    ∀ I, offers s I i = .inl (some true) := by
  have mode := (mem_filter.mp hi).2
  simp [markPlan, marks, isMarked, seedMark, mode, offers, seedPort, decision]

/-- The auxiliary measurement fills exactly the cleared first words. -/
theorem prior_read (x : Source m k b n) :
    priorRead (readout x) = rawPair x.1.1 (marks x.1.2.1) (marks x.1.2.2) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext i
  refine Prod.ext ?_ rfl
  let s := x.1.2.1
  let u := x.1.1.1
  let r := message (markPlan (marks s)).1 u
  change (if i ∈ held s then 0 else (r i).1) +
      (if i ∈ (markPlan (marks s)).2 then 0 else retain u (held s) i) = (r i).1
  by_cases hi : i ∈ held s
  · obtain ⟨free, full, _⟩ := retained s i hi
    simp [hi, free, r, message, full, retain]
  · simp [hi, retain]

private theorem surviving_offers (s : Seeds b n) (I : Masks n) :
    surviving (markPlan (marks s)) I = draws (fun i => width (offers s I i)) (hashes s) := by
  funext i
  simp only [surviving, markPlan, marks, offers, hashes, draws, mem_filter, mem_univ, true_and]
  rcases mode : (s i).1 with (_ | (_ | _)) | ⟨⟩ <;>
    by_cases hi : i ∈ I <;> cases bit : (s i).2.2.1 <;>
    simp [seedMark, mode, isMarked, seedPort, decision, hi, bit, Noncomputability.Sampling.Nomination.width, offer] <;>
    split <;> rfl

private theorem measured_saved (K : Keeps n) (x : Source m k b n) :
    (postRead K (readout x)).2.2.2 = (savePair K.1 K.2 (priorRead (readout x))).2.2 := by
  have fill : PublicReport.fill (posted K (saved K (readout x).1)) (readout x).2 =
      (fun i => if i ∈ (prior (readout x).1).1.2 then 0 else (readout x).2 i) := by
    funext i
    let s := x.1.2.1
    let v := retain x.1.1.1 (held s) i
    change (if offers s K.1 i = .inl (some true) then v else 0) =
      (if i ∈ (markPlan (marks s)).2 then 0 else v)
    by_cases hi : i ∈ held s
    · obtain ⟨free, _, posted⟩ := retained s i hi
      rw [if_pos (posted K.1), if_neg free]
    · simp [v, retain, hi]
  rw [priorRead, (mark_fill K.1 K.2 (prior (readout x).1) (readout x).2).2]
  simp only [postRead, PublicReport.complete, fill]
  rfl

/-- Applying the survival masks commutes with completing the reports.
A surviving nomination changes neither a width nor a hash table. -/
theorem post_read (K : Keeps n) (x : Source m k b n) :
    postRead K (readout x) = result (trial K x) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  rw [measured_saved, prior_read, (mark_raw _ _ _ _ _).2]
  unfold remaining Sampling.kept
  rw [surviving_offers, surviving_offers]
  rfl

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.SourceMass -/
section
/-! # The two laws from a common experiment on correlated arrays -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private def joint {X Y : Type} (p : X → ℝ) (q : Y → ℝ) (z : X × Y) := p z.1 * q z.2

private theorem identity_law {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ) :
    law p id = p := by
  funext x
  rw [law, sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  · simp

private theorem forget {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : X → ℝ) (q : Y → ℝ) (hq : ∑ y, q y = 1) : law (joint p q) Prod.fst = p := by
  funext x
  simp [law, joint, Fintype.sum_prod_type, ← mul_sum, hq]

private theorem together {X Y U V : Type} [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq V]
    {p : X → ℝ} {q : Y → ℝ} {r : U → ℝ} {s : V → ℝ} {f : X → U} {g : Y → V}
    (h : law p f = r) (k : law q g = s) :
    law (joint p q) (Prod.map f g) = joint r s := by
  subst r s
  exact pair_push p q f g

private theorem change_order {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) {p : X → ℝ} {q : Y → ℝ} (h : ∀ x, p x = q (e x)) :
    law p e = q := by
  funext y
  calc
    _ = ∑ x, if e x = y then q (e x) else 0 := by simp only [law, h]
    _ = _ := (e.sum_comp (fun u => if u = y then q u else 0)).trans (by simp)

private theorem through {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {p : X → ℝ} {q : Y → ℝ} {r : Z → ℝ}
    {f : X → Y} {g : Y → Z} (e : law p f = q) (h : law q g = r) :
    law p (g ∘ f) = r := by
  rw [← h, ← e, law_then]
  rfl

variable {m k Δ b : ℕ} {p F : ℝ}
    (r : BellPlan m k Δ b p F) (g : OfferGraph r.n Δ) (q : Arrays b r.n → ℝ)

theorem source_marks (uses : r.Uses g) :
    law (sourceMass r g q) (fun x => (x.1.1,marks x.1.2.1,marks x.1.2.2)) =
      planLaw q (markLaw (fun i => (r.e.symm i).2) (4/5) (rawRate p) (rawRate p))
        (markLaw (fun i => (r.e.symm i).2) 0 p 0) := by
  let τ := fun i : Fin r.n => (r.e.symm i).2
  have hx := row_marks b (4/5) (rawRate p) (rawRate p) (p^3) τ (g.rate (p^5))
  have hy := row_marks b 0 p 0 (p^3) τ (fun j i => g.rate (p^5) i j)
  have hc := (coin_product m r.V r.γ uses.2.2.2.2).2.1
  exact through (forget _ _ hc) (together (identity_law q) (together hx hy))

/-- First pair each seed with its survival bit. Then only the two
port laws and two independent uniform tables remain. -/
theorem source_trial
    (uses : r.Uses g) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    law (maskedMass r g q) (fun z => trial z.1 z.2) = r.reportMass q := by
  have ht : ∀ i, r.markRate i ∈ Set.Icc (0:ℝ) 1 :=
    OfferGraph.mark_range (fun i => (r.e.symm i).2)
  obtain ⟨l,h⟩ := g.feasible p r.markRate hp adm ht
  have left := row_ports b (4/5) (rawRate p) (rawRate p) (p^3) r.markRate (g.rate (p^5)) l.pos
  have right := row_ports b 0 p 0 (p^3) r.markRate (fun j i => g.rate (p^5) i j) h.pos
  have mid := together (together (identity_law q) (together left right))
    (identity_law (coinMass r.V r.γ : Coins m k → ℝ))
  let D := Seeds b r.n × Masks r.n
  let E := (Fin r.n → Noncomputability.Sampling.Nomination.Port r.n) × (Fin r.n → Hash b)
  let start : Keeps r.n × Source m k b r.n ≃ (Arrays b r.n × D × D) × Coins m k :=
    { toFun := fun z => ((z.2.1.1,(z.2.1.2.1,z.1.1),(z.2.1.2.2,z.1.2)),z.2.2)
      invFun := fun w => ((w.1.2.1.2,w.1.2.2.2),(w.1.1,w.1.2.1.1,w.1.2.2.1),w.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let finish : (Arrays b r.n × E × E) × Coins m k ≃ TrialCoin m k b r.n :=
    { toFun := fun w => ((((w.1.2.1.2,w.1.2.2.2),w.1.1),w.1.2.1.1,w.1.2.2.1),w.2)
      invFun := fun z => ((z.1.1.2,(z.1.2.1,z.1.1.1.1),(z.1.2.2,z.1.1.1.2)),z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine through (change_order start ?_) (through mid (change_order finish ?_))
  · intro x
    simp only [maskedMass, keepMass, sourceMass, planLaw, joint, start, Equiv.coe_fn_mk]
    ring
  · intro y
    obtain ⟨A, _, ht', _⟩ := uses.2.2.1
    simp only [joint, rowPorts, finish, Equiv.coe_fn_mk, BellPlan.reportMass,
      Nomination.mass, ht', OfferGraph.test, Tables, Fintype.card_prod, Nat.cast_mul, mul_inv]
    ring

theorem source_prior (uses : r.Uses g) :
    law (law (sourceMass r g q) readout) priorRead =
      law (planLaw q (markLaw (fun i => (r.e.symm i).2) (4/5) (rawRate p) (rawRate p))
        (markLaw (fun i => (r.e.symm i).2) 0 p 0))
        (fun z => rawPair z.1 z.2.1 z.2.2) := by
  rw [law_then, ← source_marks r g q uses, law_then]
  simp only [prior_read]

theorem source_post
    (uses : r.Uses g) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    law (fun z : Keeps r.n × Record m k b r.n × Rows b r.n =>
        keepMass p z.1 * law (sourceMass r g q) readout z.2)
      (fun z => postRead z.1 z.2) = r.publicLaw q := by
  have step := together (identity_law (keepMass p : Keeps r.n → ℝ))
    (show law (sourceMass r g q) readout = _ from rfl)
  unfold BellPlan.publicLaw
  rw [← source_trial r g q uses hp adm, law_then]
  change law (joint (keepMass p) (law (sourceMass r g q) readout)) _ = _
  rw [← step, law_then]
  simp only [Prod.map, id_eq, post_read]
  rfl

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ReportRunModel -/
section
/-! # The quantum identities that remain after fixing the array law -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

/-- For the given joint law q, the formal excess X need only be a lower
bound on the excess computed from the output. The three classical tests
are proved separately from the joint measurement. -/
structure ReportRun (L : PermutationTest) (r : BellPlan m k Δ b p F)
    (reps : Fin L.queries → Option (Fin k)) (q : Arrays b r.n → ℝ) (X u ξ S : ℝ) where
  A : Type
  [fa : Fintype A]
  [da : DecidableEq A]
  δ : Masks r.n → Masks r.n → QIT.State (Arrays b r.n × A)
  measure : Masks r.n → Masks r.n → QIT.Channel A (Survivors b r.n)
  deletion : MeasuresDeletion q (fun i => (r.e.symm i).2) (4/5) (rawRate p) (rawRate p) p δ measure
  B : Type
  [fb : Fintype B]
  [db : DecidableEq B]
  ρ : QIT.State (PublicReport m k b r.n × B)
  diag : ∀ i j, i ≠ j → ReferencePurity.block ρ.matrix i j = 0
  start : (m+1:ℝ)*u + X - 246*r.n - quantumLoss p δ ≤ ρ.vonNeumann
  Γ : QIT.Channel B (Rows b r.n)
  observed : law (observationLaw Γ ρ) (fun j => PublicReport.complete j.1 j.2) = r.publicLaw q
  final : ReplacementBlock m ξ (b*p^31) (PublicReport.run r.e r.V r.G ρ).vonNeumann
    (∑ z, q z * Repair.rejection L reps (agrees r.e z)) S


end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.MeasuredMarks -/
section
/-! # All deletion readouts from one joint report law -/

namespace Noncomputability.Sampling
open Control Survival Sharing Switching Pivot Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n k : ℕ} {q : Arrays b n → ℝ} {τ : Fin n → Fin k} {θ a u p : ℝ}
    {B : Type} [Fintype B] [DecidableEq B]
    {ρ : QIT.State (Survivors b n × B)} {Γ : QIT.Channel B (Rows b n)}
    (h : MeasuredMarks q τ θ a u p ρ Γ)

include h

theorem MeasuredMarks.joint (I J : Masks n) :
    law (observationLaw Γ ρ)
      (fun j => (dropPair I J j.1,fillPair (savePair I J j.1) j.2)) =
    law (planLaw q (markLaw τ θ a u) (markLaw τ 0 p 0)) (fun t =>
      let D := markPlan t.2.1
      let E := markPlan t.2.2
      (erased D E I J t.1, remaining D E I J t.1)) := by
  let f := fun a : Survivors b n => (dropPair I J a, savePair I J a)
  unfold MeasuredMarks at h
  have e := congrArg (fun q => law q f) h
  have filled (a : Survivors b n) (z : Rows b n) :
      f (fillPair a z) = (dropPair I J a, fillPair (savePair I J a) z) := by
    obtain ⟨l,r⟩ := mark_fill I J a z
    exact Prod.ext l r
  have raw (x : Arrays b n) (s t : Marks b n) : f (rawPair x s t) =
      (erased (markPlan s) (markPlan t) I J x, remaining (markPlan s) (markPlan t) I J x) := by
    obtain ⟨l,r⟩ := mark_raw I J x s t
    exact Prod.ext l r
  simpa only [law_then,filled,raw] using e

/-- The erased tuples can be read jointly with the survivors for every
pair of masks. The measurement acts on the surviving registers alone. -/
theorem MeasuredMarks.deletion :
    ∃ Φ : Masks n → Masks n → QIT.Channel (Survivors b n × B) (Survivors b n),
      MeasuresDeletion q τ θ a u p
        (fun I J => splitOutput (dropPair I J) (savePair I J) ρ) Φ := by
  choose Φ eq using fun (I J : Masks n) =>
    split_observed (dropPair I J) (savePair I J) Γ ρ
      (fun j => fillPair j.1 j.2)
  refine ⟨Φ, ?_⟩
  intro I J
  refine (eq I J).trans ?_
  simp only [h.joint I J]

theorem MeasuredMarks.surviving (I J : Masks n) :
    law (observationLaw Γ (encodeRecord (savePair I J) ρ)) (fun j => fillPair j.1 j.2) =
      law (planLaw q (markLaw τ θ a u) (markLaw τ 0 p 0))
        (fun t => remaining (markPlan t.2.1) (markPlan t.2.2) I J t.1) := by
  have e := congrArg (fun q => law q Prod.snd) (h.joint I J)
  rw [observation_push,law_then]
  simpa only [law_then] using e


end Noncomputability.Sampling
end

/- Noncomputability.SourceRun -/
section
/-! # A single auxiliary measurement for the entire comparison stage -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ} {B : Type} [Fintype B] [DecidableEq B]
    (r : BellPlan m k Δ b p F) (g : OfferGraph r.n Δ)
    {q : Arrays b r.n → ℝ} {σ : QIT.State (Record m k b r.n × B)}
    {Γ : QIT.Channel B (Rows b r.n)}

theorem prior_law (uses : r.Uses g) (meas : Measured r g q σ Γ) :
    ∃ Λ : QIT.Channel (Tape m k b r.n × B) (Rows b r.n),
      MeasuredMarks q (fun i => (r.e.symm i).2) (4/5) (rawRate p) (rawRate p) p (startState σ) Λ := by
  obtain ⟨Λ,h⟩ := split_readout prior Prod.fst Γ σ
  refine ⟨Λ, ?_⟩
  unfold MeasuredMarks startState
  unfold Measured at meas
  rw [h, law_then, meas]
  exact source_prior r g q uses

theorem compare_law
    (uses : r.Uses g) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (meas : Measured r g q σ Γ) (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K)
    (one : ∑ K : Keeps r.n, keepMass p K = 1) :
    ∃ Λ : QIT.Channel ((Keeps r.n × Tape m k b r.n) × B) (Rows b r.n),
      law (observationLaw Λ (compareState p nn one σ))
        (fun j => PublicReport.complete j.1 j.2) = r.publicLaw q := by
  obtain ⟨Λ,h⟩ := split_readout publicPart sidePart Γ
    (choiceOutput (keepMass p) nn one saved σ)
  refine ⟨Λ, ?_⟩
  unfold compareState
  unfold Measured at meas
  rw [h, law_then, choice_law, law_then, meas]
  exact source_post r g q uses hp adm

/-- The channel uses only the reports and public choices. The measurement
on the remaining registers enters the entropy bounds alone. -/
theorem run_of_source {L : PermutationTest} (reps : Fin L.queries → Option (Fin k))
    (uses : r.Uses g) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    {X u ξ S : ℝ} (diag : ∀ i j, i ≠ j → ReferencePurity.block σ.matrix i j = 0)
    (meas : Measured r g q σ Γ)
    (start : (m+1:ℝ)*u + X - 246*r.n ≤ σ.vonNeumann + bits (keepMass p : Keeps r.n → ℝ))
    (replace : ∀ nn one, ReplacementBlock m ξ (b*p^31)
      (PublicReport.run r.e r.V r.G (compareState p nn one σ)).vonNeumann
      (∑ z, q z * Repair.rejection L reps (agrees r.e z)) S) :
    Nonempty (ReportRun L r reps q X u ξ S) := by
  have h : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.trans (by norm_num)⟩
  obtain ⟨nn,one⟩ := keep_valid r.n p h
  obtain ⟨Λ,before⟩ := prior_law r g uses meas
  obtain ⟨Φ,del⟩ := before.deletion
  obtain ⟨Ψ,after⟩ := compare_law r g uses hp adm meas nn one
  refine ⟨{
    A := Survivors b r.n × Tape m k b r.n × B
    δ := fun I J => splitOutput (dropPair I J) (savePair I J) (startState σ)
    measure := Φ, deletion := del
    B := (Keeps r.n × Tape m k b r.n) × B
    ρ := compareState p nn one σ
    diag := split_diagonal publicPart sidePart _
    start := ?_
    Γ := Ψ, observed := after, final := replace nn one }⟩
  rw [compare_entropy p nn one σ h diag]
  exact sub_le_sub start le_rfl

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.LocalSource -/
section
/-! # A fixed single-use flag law for the converse -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest

variable {m k n b Δ : ℕ} {p F : ℝ}

theorem fixed_bias (r : BellPlan m k Δ b p F) (i : Fin k) (hi : i ∈ r.V) :
    r.γ i = checkBias p i := by
  rw [r.rate i hi, r.initial i, r.other i]
  rfl

theorem one_use_law (b : ℕ) (g : OfferGraph k Δ) (p : ℝ) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    (∀ x : LocalTape b k, 0 ≤ oneUse g p x) ∧ (∑ x : LocalTape b k, oneUse g p x) = 1 := by
  refine ⟨local_nonneg b g (checkBias p) p ?_ hp adm, local_total b g _ p⟩
  obtain ⟨A,_⟩ := paired_source (b := b) (1 : Equiv.Perm (Fin k))
  intro i _
  have valid := (g.bias_range A p typeShare hp (OfferGraph.mark_range id) i).2
  obtain ⟨l,r⟩ := g.typed_widths A p id i
  change meanFraction (g.test A p typeShare).p i = _ at l
  change meanFraction (g.test A p typeShare).r i = _ at r
  rw [l,r] at valid
  exact valid

private theorem local_eq (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (sites : r.V = g.S) :
    (oneUse g p : LocalTape b k → ℝ) = localMass g r.γ p := by
  have c : checkBit g.S (checkBias p) = checkBit g.S r.γ := by
    funext i z
    by_cases hi : i ∈ g.S
    · simp [checkBit,hi,fixed_bias r i (sites.symm ▸ hi)]
    · simp [checkBit,hi]
  unfold oneUse localMass
  rw [c]

/-- The law and its entropy use only the one-site graph and the scale.
Neither depends on the action being tested. -/
theorem one_use_flags (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S) :
    law (fun x : Site m → LocalTape b k => ∏ v, oneUse g p (x v))
        (numberTape r.e) = tapeMass r h ∧
      bits (tapeMass r h) + bits (keepMass p : Keeps r.n → ℝ) = (m+1:ℝ) * flagCost b g p := by
  unfold flagCost
  rw [local_eq r g sites]
  exact ⟨tape_law r g h uses edges sites, tape_entropy r g h uses edges sites⟩

theorem measured_source (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    {B : Type} [Fintype B] [DecidableEq B] {q : Arrays b r.n → ℝ}
    {σ : QIT.State (Record m k b r.n × B)} {Γ : QIT.Channel B (Rows b r.n)}
    (meas : MeasuredLocally r g q σ Γ) : Measured r h q σ Γ := by
  unfold MeasuredLocally at meas
  unfold Measured
  rw [local_eq r g sites] at meas
  rw [← local_source r g h uses edges sites q, law_then]
  exact meas

/-- The initial bound can charge the conditional entropy given the tape.
The two later masks contribute their entropy exactly once. -/
theorem run_of_local {L : PermutationTest} (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (reps : Fin L.queries → Option (Fin k)) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    {B : Type} [Fintype B] [DecidableEq B] {q : Arrays b r.n → ℝ}
    {σ : QIT.State (Record m k b r.n × B)} {Γ : QIT.Channel B (Rows b r.n)}
    (meas : MeasuredLocally r g q σ Γ)
    {X u ξ S : ℝ} (diag : ∀ i j, i ≠ j → ReferencePurity.block σ.matrix i j = 0)
    (start : (m+1:ℝ)*(u-flagCost b g p) + X - 246*r.n ≤ σ.vonNeumann - bits (tapeMass r h))
    (replace : ∀ nn one, ReplacementBlock m ξ (b*p^31)
      (PublicReport.run r.e r.V r.G (compareState p nn one σ)).vonNeumann
      (∑ z, q z * Repair.rejection L reps (agrees r.e z)) S) :
    Nonempty (ReportRun L r reps q X u ξ S) := by
  have read := measured_source r g h uses edges sites meas
  refine run_of_source r h reps uses hp adm diag read ?_ replace
  have cost := (one_use_flags r g h uses edges sites).2
  linarith only [cost,start]

end Noncomputability.Sampling.Pivot.ReportDraw
end


