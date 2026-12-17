-- Prove2me | Definitions.hex_9b.hex_75.Def_RPLib_FX_RkF_006
-- name    : RPLib_FX_RkF_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:22:11.914479+00:00
-- url     : https://prove2.me/theorems/9b75d0ab-5409-5583-af4e-c954ea11d355
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 006
-- statement:
--   File 006 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
--   * `S4.Def_RP_EtArith_B3_SepD`: S4-EtArith-B3 (E), step SepD: trivial inertia gives Galois residue extensions
--   * `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--   * `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
--   * `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_6b.hex_55.Def_RPLib_FX_EtArithC2_001
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005
import Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007
import Definitions.hex_b1.hex_c1.Def_RPLib_FX_Lisse2D_167

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 006

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
* `S4.Def_RP_EtArith_B3_SepD`: S4-EtArith-B3 (E), step SepD: trivial inertia gives Galois residue extensions
* `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
* `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
* `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_LefO =====
section

/-!
# S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)

`Λ` is a finite local ring, free of finite rank over `ℤ/l^n`, whose maximal ideal is principal, `(ϖ)` with `ϖ` of exact
nilpotency index `a` (for `O` a DVR finite free over `ℤ_l`: `Λ = O/l^n`, `a = e n`).
* `charP_residue_of_cast`: the residue field of a local ring killed by `l^N` has characteristic `l`;
* `cone_free_O`: the cone terms `K¹(M)`, `K²(M)` are free and finite over `Λ` for free finite `M`;
* **`lefschetz_main_O`**: `Tr(F^m | M) - Tr(F^m | K¹(M)) + Tr(F^m | K²(M)) = Σ_{u ∈ U(𝔽_{q^m})} Tr(τ(π F_u)⁻¹ | M)`
  over `Λ`: the Lefschetz numbers over `Λ` are those over `ℤ/l^n` (`lefschetz_frob_pow_bc`), i.e. point counts
  (`lefschetz_count_main`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue

section O

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **The trace formula over `Λ`** (`Λ` free over `ℤ/l^n`, local with principal maximal ideal; e.g. `O/l^n`). -/
theorem lefschetz_main_O (l n k : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] [Algebra (ZMod (l ^ n)) Λ]
    [Module.Free (ZMod (l ^ n)) Λ] [Module.Finite (ZMod (l ^ n)) Λ]
    {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {a : ℕ} (ha : ϖ ^ a = 0) (ha' : ∀ b < a, ϖ ^ b ≠ 0)
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] [Fintype (ConjClasses Gf)] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    [Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π)]
    [∀ s, Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s).map π)]
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (hkv : (Fintype.card Gf).factorization l ≤ k)
    {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] [Module.Free Λ M] [Module.Finite Λ M]
    (τ : Representation Λ Gf M)
    {m : ℕ} (hm : 0 < m) {r : ℕ} (hmr : m * Fintype.card Gf ∣ r) (hQ : 1 < p ^ (e * r))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m))
    (ιS : kStar (Rfin Fq K) K hq r →+* Ω) (S : Finset (Rfin Fq K →+* Ω))
    (hS : ∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) ∧
      Fr.comp u = u))
    (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K)
    (hFu : ∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
        ∀ x, w (incStar (Rfin Fq K) K hq r hQ x) = ιS x) :
    LinearMap.trace Λ M (τ (π φ⁻¹) ^ m) -
        LinearMap.trace Λ _ (frob1 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq)) φ⁻¹
          (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) ^ m) +
        LinearMap.trace Λ _ (frob2 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq))
          (bdryInf Fq K).inertia φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
          (trueCompat (bdryInf Fq K) φ⁻¹) ^ m) =
      ∑ u ∈ S, LinearMap.trace Λ M (τ (π (Fu u))⁻¹) := by
  classical
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsLocalRing (ZMod (l ^ n)) := isLocalRing_zmod_pow l n hl hn
  haveI : CharP (IsLocalRing.ResidueField (ZMod (l ^ n))) l := charP_residue_zmod l n hn
  have hΛn : ((l ^ n : ℕ) : ZMod (l ^ n)) = 0 := ZMod.natCast_self _
  have hΛ : ((l ^ n : ℕ) : Λ) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (l ^ n)) Λ), hΛn, map_zero]
  haveI : CharP (IsLocalRing.ResidueField Λ) l := charP_residue_of_cast hΛ
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have hall' := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU
    (ZMod (l ^ n)) n
  have hallI' : ∀ s, H2All (ZMod (l ^ n)) (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s (ZMod (l ^ n)) n
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU Λ n
  have hallI : ∀ s, H2All Λ (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s Λ n
  haveI := finite_Z1_regRep_geo Fq K hq he l n rfl hlq hM hMU π hπM
  haveI := fun s => finite_Z1_regRep_inertia Fq K hq he l n rfl hlq hM hMU π hπM s
  let b := Module.Free.chooseBasis (ZMod (l ^ n)) Λ
  haveI := finite_Z1_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
  haveI := fun s => finite_Z1_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s)
  obtain ⟨P⟩ : Nonempty (Sylow l Gf) := inferInstance
  letI : Fintype (P : Subgroup Gf) := Fintype.ofFinite _
  have hρ0 := isProj_ρPC_of_sylow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    (zmod_maximalIdeal_eq l n hn) (zmod_l_pow_eq_zero l n) (fun _ h => zmod_l_pow_ne_zero l n h)
    hΛn hall' hallI' hπ (P : Subgroup Gf) P.isPGroup' P.not_dvd_index
  have hρΛ := isProj_ρPC_of_sylow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    hϖ ha ha' hΛ hall hallI hπ (P : Subgroup Gf) P.isPGroup' P.not_dvd_index
  have hPC0 := pc_free_finite π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    (zmod_maximalIdeal_eq l n hn) (zmod_l_pow_eq_zero l n) (fun _ h => zmod_l_pow_ne_zero l n h)
    hΛn hall' hallI' hπ
  have hPCΛ := pc_free_finite π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    hϖ ha ha' hΛ hall hallI hπ
  haveI := hPC0.1
  haveI := hPC0.2
  haveI := hPCΛ.1
  haveI := hPCΛ.2
  have H := lefschetz_frob_pow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
    (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) τ hΛ hall hallI hπ m hρΛ
  refine H.trans ((sum_class_ptCount S (fun u => π (Fu u)) _ (fun γ => ?_) _).trans
    (Finset.sum_congr rfl fun u _ => ?_))
  · rw [lefschetz_frob_pow_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) m hρ0
      (ConjClasses.mk γ),
      lefschetz_count_main Fq K hq he l n k hn hlq hM hMU π hπM hπ hφ hkv hm hmr hQ Fr hFr ιS S hS Fu hFu γ,
      map_natCast]
  · rw [twChar_mk (isEquivariant_id (ρ := τ)), LinearMap.comp_id]

end O

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B3_SepD =====
section

/-!
# S4-EtArith-B3 (E), step SepD: trivial inertia gives Galois residue extensions

`S/R` a finite flat extension of domains with a finite Galois group `G` (`IsGaloisGroup G R S`), `Q ⊂ S`
maximal over `p ⊂ R`. No perfectness of the residue fields is assumed.
* `card_stabilizer_eq_mul`: `|Stab(Q)| = e · f` (Mathlib's fundamental identity and orbit–stabilizer);
* `card_stabilizer_eq_card_aut`: if the inertia group of `Q` is trivial, `|Stab(Q)| = |Aut((S/Q)/(R/p))|`;
* **`isGalois_quot_of_inertia_eq_bot`**: then `(S/Q)/(R/p)` is Galois (`|Aut| = e f ≥ f ≥ |Aut|`), in particular
  separable. This is the input that the residue extension of an unramified cover along a curve is separable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open Ideal
open scoped Pointwise

section SepD

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  [Module.Finite R S] [Module.Flat R S] (G : Type) [Group G] [Finite G] [MulSemiringAction G S]
  [IsGaloisGroup G R S]

/-- `|Stab(Q)| = e · f` for a prime `Q` over `p`. -/
theorem card_stabilizer_eq_mul (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p] :
    Nat.card (MulAction.stabilizer G Q) = p.ramificationIdxIn S * p.inertiaDegIn S := by
  have h1 := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
  have h2 : (p.primesOver S).ncard * Nat.card (MulAction.stabilizer G Q) = Nat.card G := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver R S G p Q]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G Q)
  have h0 : 0 < (p.primesOver S).ncard := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, zero_mul] at h2
    exact (Nat.card_pos (α := G)).ne' h2.symm
  exact Nat.eq_of_mul_eq_mul_left h0 (h2.trans h1.symm)

/-- With trivial inertia, `|Stab(Q)| = |Aut((S/Q)/(R/p))|`. -/
theorem card_stabilizer_eq_card_aut (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p]
    (hI : Q.inertia G = ⊥) :
    Nat.card (MulAction.stabilizer G Q) = Nat.card ((S ⧸ Q) ≃ₐ[R ⧸ p] (S ⧸ Q)) := by
  have hbot : Q.inertia (MulAction.stabilizer G Q) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    have hg' : (g : G) ∈ Q.inertia G := hg
    rw [hI, Subgroup.mem_bot] at hg'
    exact Subtype.ext hg'
  have h4 : Nat.card (Q.inertia (MulAction.stabilizer G Q)) = 1 := by
    rw [hbot]
    exact Subgroup.card_bot
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Q.inertia (MulAction.stabilizer G Q))
  rw [h4, mul_one] at h3
  rw [h3]
  exact Nat.card_congr (Ideal.Quotient.stabilizerQuotientInertiaEquiv G p Q).toEquiv

attribute [local instance] Ideal.Quotient.field in
/-- **Trivial inertia ⟹ Galois residue extension** (no perfectness assumption). -/
theorem isGalois_quot_of_inertia_eq_bot [FaithfulSMul R S] (p : Ideal R) [p.IsMaximal] (Q : Ideal S)
    [Q.IsMaximal] [Q.LiesOver p] [Module.Finite (R ⧸ p) (S ⧸ Q)] (hI : Q.inertia G = ⊥) :
    IsGalois (R ⧸ p) (S ⧸ Q) := by
  classical
  have hf : Module.finrank (R ⧸ p) (S ⧸ Q) = p.inertiaDegIn S := by
    rw [inertiaDegIn_eq_inertiaDeg p Q G, inertiaDeg_eq_of_isMaximal p Q]
  have he : p.ramificationIdxIn S ≠ 0 := ramificationIdxIn_ne_zero G
  have hle : Module.finrank (R ⧸ p) (S ⧸ Q) ≤ Nat.card ((S ⧸ Q) ≃ₐ[R ⧸ p] (S ⧸ Q)) := by
    rw [← card_stabilizer_eq_card_aut G p Q hI, card_stabilizer_eq_mul G p Q, hf]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
  have hge : Nat.card ((S ⧸ Q) ≃ₐ[R ⧸ p] (S ⧸ Q)) ≤ Module.finrank (R ⧸ p) (S ⧸ Q) := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  exact IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm hge hle)

end SepD

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepL =====
section

/-!
# S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization

`L0` a finite Galois subextension of `K̄/K` unramified over `A` (`IsUnramifiedSub A K L0`), `Rp` a
Dedekind subring of `K` containing `A` (in use: the localization of `A` at a height-one prime).
* `iO`: the inclusion `integralClosure A L0 → integralClosure Rp L0`, `Gal(L0/K)`-equivariant;
* `inertia_S_eq_bot`: every inertia group of `Gal(L0/K)` on `integralClosure Rp L0` is trivial;
* `isGaloisGroup_S`: `Gal(L0/K)` is a Galois group of `integralClosure Rp L0` over `Rp`;
* **`isGalois_quot_S`**: for `Q` maximal over a maximal `p ⊂ Rp`, the residue extension is Galois
  (SepD: finite flat with trivial inertia);
* `exists_sep_poly`: a lift `G' ∈ Rp[X]` of a separable residue polynomial with `G'(s) ∈ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson
open scoped Pointwise

section SepL

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

theorem mk_aeval_map (p : Ideal Rp) (Q : Ideal (integralClosure Rp L0)) [Q.LiesOver p]
    (s : integralClosure Rp L0) (G' : Polynomial Rp) :
    Ideal.Quotient.mk Q (Polynomial.aeval s G') =
      Polynomial.aeval (Ideal.Quotient.mk Q s) (G'.map (Ideal.Quotient.mk p)) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  rfl

end SepL

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbU =====
section

/-!
# S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified

`L0 ∈ unramSet A K`, `ψ0 : integralClosure A L0 → L̄` compatible with `A → B → L` (`hψ0`).
`Lpsi ψ0 = L(ψ0(O_{L0}))`:
* `normal_Lpsi` (roots of `minpoly A y` lie in `range ψ0`), `isSeparable_Lpsi` (SepT, needs the
  Dedekind localization `Rp` of `A` at `P = ker (A → B)`), `finiteDimensional_Lpsi` (`A` noetherian);
* `psiL`, `psiB`: `ψ0` into `Lpsi ψ0` and into `integralClosure B (Lpsi ψ0)`;
* **`isUnramifiedSub_Lpsi`**: inertia of `Gal(Lpsi/L)` is trivial (lift to `Gal(L0/K)`, which lands in
  an inertia group of `L0`, trivial);
* **`mem_unramSet_Lpsi`**: `Lpsi ψ0 ∈ unramSet B L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section EmbU

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [Field L] [Algebra B L] [Algebra A B]
  (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]

/-- The level `L(ψ0(O_{L0}))` inside `L̄`. -/
abbrev Lpsi (ψ0 : integralClosure A L0 →+* AlgebraicClosure L) :
    IntermediateField L (AlgebraicClosure L) :=
  IntermediateField.adjoin L (Set.range ψ0)

variable (ψ0 : integralClosure A L0 →+* AlgebraicClosure L)
  (hψ0 : ∀ a, ψ0 (algebraMap A _ a) =
    algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))

/-- `ψ0` into `Lpsi ψ0`. -/
def psiL : integralClosure A L0 →+* Lpsi L0 ψ0 where
  toFun y := ⟨ψ0 y, IntermediateField.subset_adjoin L _ ⟨y, rfl⟩⟩
  map_one' := Subtype.ext (map_one ψ0)
  map_mul' x y := Subtype.ext (map_mul ψ0 x y)
  map_zero' := Subtype.ext (map_zero ψ0)
  map_add' x y := Subtype.ext (map_add ψ0 x y)

theorem coe_psiL (y : integralClosure A L0) : ((psiL L0 ψ0 y : Lpsi L0 ψ0) : AlgebraicClosure L) = ψ0 y :=
  rfl

/-- The inclusion `Lpsi ψ0 → L̄` over `B`. -/
def valB : Lpsi L0 ψ0 →ₐ[B] AlgebraicClosure L :=
  { (Lpsi L0 ψ0).val.toRingHom with commutes' := fun _ => rfl }

include hψ0

theorem finiteDimensional_Lpsi [IsNoetherianRing A] : FiniteDimensional L (Lpsi L0 ψ0) := by
  haveI : Module.Finite A (integralClosure A L0) :=
    IsIntegralClosure.finite A K L0 (integralClosure A L0)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A L0)
  have heq : Lpsi L0 ψ0 = IntermediateField.adjoin L (ψ0 '' (s : Set (integralClosure A L0))) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ Submodule.span A (s : Set (integralClosure A L0)) := by
        rw [hs]
        exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem x hx => exact IntermediateField.subset_adjoin L _ ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul, hψ0]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) hx
    · exact IntermediateField.adjoin_le_iff.2
        ((Set.image_subset_range _ _).trans (IntermediateField.subset_adjoin L _))
  rw [heq]
  haveI : Finite (ψ0 '' (s : Set (integralClosure A L0))) := (s.finite_toSet.image _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

end EmbU

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_FibBound_B_Dec =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group

* **`stabilizer_eq_top_of_irreducible`** (general; `S/R` finite flat with Galois group `G`, `Q` maximal over
  maximal `p`): if `θ ∈ S` is a root mod `Q` of `F̄ = F mod p`, `F̄` irreducible and `|G| ≤ deg F`, then
  `Stab(Q) = G` (`|Stab| = e·f ≥ f ≥ deg F̄ ≥ |G|`).
* **`stabilizer_eq_top_S`**: the instance for `S = integralClosure Rp L0` (SepL setting), with `θ` from
  `integralClosure A L0` and `F ∈ A[T]`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section General

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  [Module.Finite R S] [Module.Flat R S] (G : Type) [Group G] [Finite G] [MulSemiringAction G S]
  [IsGaloisGroup G R S]

attribute [local instance] Ideal.Quotient.field in
/-- **Full decomposition group from an irreducible residue polynomial.** -/
theorem stabilizer_eq_top_of_irreducible [FaithfulSMul R S] (p : Ideal R) [p.IsMaximal] (Q : Ideal S)
    [Q.IsMaximal] [Q.LiesOver p] (F : R[X]) (hF : F.Monic) (hdeg : Nat.card G ≤ F.natDegree) (θ : S)
    (hθ : aeval (Ideal.Quotient.mk Q θ) (F.map (Ideal.Quotient.mk p)) = 0)
    (hirr : Irreducible (F.map (Ideal.Quotient.mk p))) : MulAction.stabilizer G Q = ⊤ := by
  classical
  have hf : Module.finrank (R ⧸ p) (S ⧸ Q) = p.inertiaDegIn S := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p Q G, Ideal.inertiaDeg_eq_of_isMaximal p Q]
  have hmin : F.map (Ideal.Quotient.mk p) = minpoly (R ⧸ p) (Ideal.Quotient.mk Q θ) :=
    minpoly.eq_of_irreducible_of_monic hirr hθ (hF.map _)
  have hn : F.natDegree ≤ Module.finrank (R ⧸ p) (S ⧸ Q) := by
    rw [← hF.natDegree_map (Ideal.Quotient.mk p), hmin]
    exact minpoly.natDegree_le _
  have he : p.ramificationIdxIn S ≠ 0 := Ideal.ramificationIdxIn_ne_zero G
  have hcard : Nat.card G ≤ Nat.card (MulAction.stabilizer G Q) := by
    rw [card_stabilizer_eq_mul G p Q, ← hf]
    exact hdeg.trans (hn.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)))
  exact Subgroup.eq_top_of_card_eq _ (le_antisymm (Subgroup.card_le_card_group _) hcard)

end General

/-! Shortcut instances: elaborating `MulAction.stabilizer (L0 ≃ₐ[K] L0) Q` for
`Q : Ideal (integralClosure Rp L0)` can time out in typeclass search; the four instances below give the
search a direct path and are defeq to the ones it would find. -/
section Shortcut

end Shortcut

section Instance

end Instance

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Range =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)

* `range_comp_eq_of_surj`: if `π : π₁(A) → G` factors through a finite level `M` and `res_M ∘ j` is onto, then
  `π ∘ j` and `π` have the same image;
* **`goodLine_range`**: over `K = k̄` (`k` finite), every `ρ : π₁(A²_K) → G` with open kernel has a slope `s0`,
  defined over a finite field, with `ρ(i_* π₁(ℓ)) = ρ(π₁(A²_K))` for the line `ℓ : X₀ = s0·X₁` and every pull point.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3

/-- Surjectivity onto one finite level gives equality of images. -/
theorem range_comp_eq_of_surj {A K : Type} [CommRing A] [Field K] [Algebra A K]
    {M : IntermediateField K (AlgebraicClosure K)} (hMU : M ≤ maxUnram A K) [Normal K M]
    {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (hker : ∀ σ, resPt A K hMU σ = 1 → π σ = 1)
    {P : Type} [Group P] (j : P →* Pi1 A K) (hj : Function.Surjective ((resPt A K hMU).comp j)) :
    (π.comp j).range = π.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨σ, rfl⟩
    exact ⟨j σ, rfl⟩
  rintro _ ⟨σ, rfl⟩
  obtain ⟨τ, hτ⟩ := hj (resPt A K hMU σ)
  exact ⟨τ, pi_eq_of_resPt_eq hMU π hker hτ⟩

end RamanujanPetersson.FibBoundB

end

end


