-- Prove2me | Definitions.hex_fd.hex_3d.Def_RPLib_FX_RkF_014
-- name    : RPLib_FX_RkF_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:45:43.428122+00:00
-- url     : https://prove2.me/theorems/fd3d1a2f-9e72-5eca-b403-a37a78299e85
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 014
-- statement:
--   File 014 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--   * `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
--   * `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_8f.hex_df.Def_RPLib_FX_RkF_002
import Definitions.hex_78.hex_59.Def_RPLib_FX_RkF_003
import Definitions.hex_14.hex_ed.Def_RPLib_FX_RkF_004
import Definitions.hex_d1.hex_90.Def_RPLib_FX_RkF_005

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 014

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
* `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
* `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B3_Act =====
section

/-!
# S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart

`A` a normal domain (the chart of `A^2`), `K = Frac A`, `B` an `A`-algebra (the curve `C = Spec B ⊂ Spec A`),
`L = Frac B`, `O_A = proChart A K A`, `O_B = proChart B L B`, and `w : O_A → O_B` a ring map restricting to
`A → B` (`IsPullPt w`).
* `splits_minpoly`: `minpoly A b` splits in `O_A`; hence **`smul_mem_range`**: `σ • w b ∈ range w` for `σ ∈ π₁(B)`;
* `resAut w hw σ`: the induced automorphism of `O_A ⧸ ker w` over `A ⧸ (ker w).under A`;
* `exists_stab`: `Stab(Q) ↠ Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (profinite Mathlib theorem; local copy of CP4a's lemma);
* `exists_lift`, `lift_unique`: some unique `δ ∈ π₁(A)` has `w (δ • b) = σ • w b` (trivial inertia);
* **`iStar w hw : π₁(B) →* π₁(A)`** with `iStar_spec` and `iStar_smul_ker` (it lands in the decomposition group).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section Act

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- `σ ∈ π₁(B)` on the subring `range w`. -/
def rangeAut (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L) :
    w.range ≃+* w.range where
  toFun y := ⟨σ • (y : proChart B L B), by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact smul_mem_range w hw σ b⟩
  invFun y := ⟨σ⁻¹ • (y : proChart B L B), by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact smul_mem_range w hw σ⁻¹ b⟩
  left_inv y := Subtype.ext (inv_smul_smul σ _)
  right_inv y := Subtype.ext (smul_inv_smul σ _)
  map_mul' x y := Subtype.ext (smul_mul' σ (x : proChart B L B) y)
  map_add' x y := Subtype.ext (smul_add σ (x : proChart B L B) y)

/-- The automorphism of `O_A ⧸ ker w` induced by `σ ∈ π₁(B)`. -/
def resAut (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L) :
    (proChart A K A ⧸ RingHom.ker w) ≃ₐ[A ⧸ (RingHom.ker w).under A] (proChart A K A ⧸ RingHom.ker w) :=
  AlgEquiv.ofRingEquiv (f := ((RingHom.quotientKerEquivRange w).trans (rangeAut w hw σ)).trans
    (RingHom.quotientKerEquivRange w).symm) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
      apply Subtype.ext
      show σ • ((RingHom.quotientKerEquivRange w (Ideal.Quotient.mk _ (algebraMap A (proChart A K A) a)) :
          w.range) : proChart B L B) = _
      rw [quotientKerEquivRange_mk, hw, smul_algebraMap_B, ← hw]
      rfl)

theorem resAut_mk (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L)
    (b : proChart A K A) :
    ((RingHom.quotientKerEquivRange w (resAut w hw σ (Ideal.Quotient.mk _ b)) : w.range) : proChart B L B) =
      σ • w b := by
  show ((RingHom.quotientKerEquivRange w ((RingHom.quotientKerEquivRange w).symm
    (rangeAut w hw σ (RingHom.quotientKerEquivRange w (Ideal.Quotient.mk _ b)))) : w.range) : proChart B L B) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- **Lift**: `σ ∈ π₁(B)` lifts to `δ` in the decomposition group of `ker w`, `w ∘ δ = σ ∘ w`. -/
theorem exists_lift (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (σ : Pi1 B L) :
    ∃ δ : Pi1 A K, δ • RingHom.ker w = RingHom.ker w ∧ ∀ b, w (δ • b) = σ • w b := by
  haveI : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  obtain ⟨δ, hδ, h⟩ := exists_stab (RingHom.ker w) (resAut w hw σ)
  refine ⟨δ, hδ, fun b => ?_⟩
  have h1 := congrArg (fun z => ((RingHom.quotientKerEquivRange w z : w.range) : proChart B L B)) (h b)
  rw [quotientKerEquivRange_mk, resAut_mk] at h1
  exact h1

variable (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- The underlying map of `i_*`. -/
def iStarFun (σ : Pi1 B L) : Pi1 A K := (exists_lift w hw σ).choose

theorem iStarFun_spec (σ : Pi1 B L) (b : proChart A K A) : w (iStarFun w hw σ • b) = σ • w b :=
  (exists_lift w hw σ).choose_spec.2 b

/-- **`i_* : π₁(C) → π₁(A)`** through the point `w` (decomposition group of `ker w`). -/
def iStar : Pi1 B L →* Pi1 A K where
  toFun := iStarFun w hw
  map_one' := lift_unique w (iStarFun_spec w hw 1) (fun b => by rw [one_smul, one_smul])
  map_mul' σ τ := lift_unique w (iStarFun_spec w hw (σ * τ)) (fun b => by
    rw [mul_smul, iStarFun_spec, iStarFun_spec, mul_smul])

theorem iStar_spec (σ : Pi1 B L) (b : proChart A K A) : w (iStar w hw σ • b) = σ • w b :=
  iStarFun_spec w hw σ b

/-- `i_* σ` is the only element with `w ∘ δ = σ ∘ w`. -/
theorem eq_iStar_iff (σ : Pi1 B L) (δ : Pi1 A K) : δ = iStar w hw σ ↔ ∀ b, w (δ • b) = σ • w b :=
  ⟨fun h b => h ▸ iStar_spec w hw σ b, fun h => lift_unique w h (iStar_spec w hw σ)⟩

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_Frob =====
section

/-!
# S4-EtArith-B3 (b) FROB and the geometric part

`B` a quotient of `A` (`algebraMap A B` onto), `w : O_A → O_B` with `IsPullPt w`, `i_* = iStar w hw`.
* **`isFrobAt_iStar`**: a Frobenius `F` at `M' ⊂ O_B` over `m ⊂ B` goes to the Frobenius at `w⁻¹ M'` over
  `m ∩ A` (`#(A/(m ∩ A)) = #(B/m)`, `card_quot_comap`);
* **`isConj_iStar_of_isFrobAt`**: every Frobenius of `π₁(A)` at a prime over `m ∩ A` is conjugate to `i_* F`;
* `isFrobPt_iStar`: the same for `Lefschetz.IsFrobPt` (points `u : B → Ω` pull back to `u ∘ (A → B)`);
* **`iStar_mem_pi1geo`**: `i_*(π₁geo(C)) ⊆ π₁geo(A)` (`q = p^e`, `e > 0`, `char K = p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz

section Frob

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

theorem isFrobPt_iStar {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : B →+* Ω) {F : Pi1 B L}
    (hF : IsFrobPt B L Fr u F) : IsFrobPt A K Fr (u.comp (algebraMap A B)) (iStar w hw F) :=
  isFrobPt_iStar' w hw Fr u (iStar_spec w hw F) hF

end Frob

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_FibBound_B_Arith =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L): **one good line over a finite field**

`𝔽_q` finite of characteristic `p`, `ρ : π₁(𝔸²_{𝔽_q}) → G` with open kernel (`𝔸² = Spec 𝔽_q[X][X]`, `F2 = Frac`).
* `GoodLineData p Fq ρ`: a finite field `k' ⊇ 𝔽_q`, `s ∈ k'`, the line `lineAr Fq k' s : 𝔽_q[X][X] → k'[t]` (inner variable
  to `s·t`, outer variable to `t`), a pull point `w` of it, and
  `ρ(i_* π₁^geo(𝔸¹_{k'})) = ρ(π₁^geo(𝔸²_{𝔽_q}))` (`image_eq`);
* **`exists_goodLineData`**: such a line exists for every `ρ` with open kernel;
* `GoodLineData.image_eq_pow` (the same with `π₁^geo` written for any powers of `p`), `GoodLineData.isFrobPt`
  (Frobenius elements at points of the line are Frobenius elements at points of `𝔸²`).

Proof: `goodLine_range` (Range) for `ρ ∘ geoC` over `K = 𝔽̄_q` gives a constant slope `s0`; `k' = 𝔽_q(s0)`; the pull point
over `K` is moved to `k'` by `wLine` (LineA), and `iStar_wLine` compares the images.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtArithB3 EtPi1Geo

/-- A good line for `ρ`, over a finite field. -/
structure GoodLineData (p : ℕ) (Fq : Type) [Field Fq] {Gf : Type} [Group Gf]
    (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) : Type 1 where
  /-- the field of definition of the line -/
  k' : Type
  [fld : Field k']
  [fin : Fintype k']
  [chr : CharP k' p]
  [algk : Algebra Fq k']
  /-- the slope -/
  s : k'
  [alg : Algebra Fq[X][X] k'[X]]
  alg_eq : algebraMap Fq[X][X] k'[X] = lineAr Fq k' s
  /-- the pull point -/
  w : proChart Fq[X][X] (F2 Fq) Fq[X][X] →+* proChart k'[X] (RatFunc k') k'[X]
  hw : IsPullPt w
  image_eq : (pi1geo k'[X] (RatFunc k') p).map (ρ.comp (iStar w hw)) = (pi1geo Fq[X][X] (F2 Fq) p).map ρ

attribute [instance] GoodLineData.fld GoodLineData.fin GoodLineData.chr GoodLineData.algk GoodLineData.alg

section Data

variable {p : ℕ} {Fq : Type} [Field Fq] {Gf : Type} [Group Gf] {ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf}

theorem GoodLineData.image_eq_pow (D : GoodLineData p Fq ρ) {e e' : ℕ} (he : 0 < e) (he' : 0 < e') :
    (pi1geo D.k'[X] (RatFunc D.k') (p ^ e)).map (ρ.comp (iStar D.w D.hw)) =
      (pi1geo Fq[X][X] (F2 Fq) (p ^ e')).map ρ := by
  rw [pi1geo_pow D.k'[X] (RatFunc D.k') p he, pi1geo_pow Fq[X][X] (F2 Fq) p he', D.image_eq]

/-- Frobenius elements transport along the good line. -/
theorem GoodLineData.isFrobPt (D : GoodLineData p Fq ρ) {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : D.k'[X] →+* Ω)
    {F : Pi1 D.k'[X] (RatFunc D.k')} (hF : IsFrobPt D.k'[X] (RatFunc D.k') Fr u F) :
    IsFrobPt Fq[X][X] (F2 Fq) Fr (u.comp (lineAr Fq D.k' D.s)) (iStar D.w D.hw F) := by
  rw [← D.alg_eq]
  exact isFrobPt_iStar D.w D.hw Fr u hF

end Data

section Image

end Image

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_EtArith_B3_Cont =====
section

/-!
# S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous

* `exists_open_res_eq_one`: for a finite unramified Galois level `L₀ ⊆ K_U` an open subgroup `V ⊆ π₁(B)` has
  `i_* σ|_{L₀} = 1` for `σ ∈ V` (witnesses `y_g` with `g • y_g - y_g ∉ Q₀` for `g ≠ 1`, `Q₀ = ker w ∩ O_{L₀}`,
  exist because the inertia at `Q₀` is trivial);
* `fixes_of_finiteDimensional`: hence for `E ⊆ K_U` finite over `K` some open `V` has `i_* V ⊆ Fix(E)`;
* **`continuous_iStar`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz
open scoped Topology

section Cont

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- At a finite unramified Galois level `L₀ ≤ K_U`, `i_* σ` restricts to `1` on `L₀` for `σ` in an open subgroup. -/
theorem exists_open_res_eq_one {L₀ : IntermediateField K (AlgebraicClosure K)} [IsGalois K L₀]
    (hL : L₀ ∈ unramSet A K) (hLU : L₀ ≤ maxUnram A K) :
    ∃ V : Subgroup (Pi1 B L), IsOpen (V : Set (Pi1 B L)) ∧ ∀ σ ∈ V, resPt A K hLU (iStar w hw σ) = 1 := by
  classical
  haveI : FiniteDimensional K L₀ := hL.1
  haveI : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  let Q₀ : Ideal (integralClosure A L₀) := (RingHom.ker w).comap (jPt A K hLU)
  haveI hQ₀ : Q₀.IsPrime := Ideal.comap_isPrime _ _
  have hin := hL.2.2 Q₀ hQ₀
  have hy : ∀ g : L₀ ≃ₐ[K] L₀, g ≠ 1 → ∃ y : integralClosure A L₀, g • y - y ∉ Q₀ := by
    intro g hg
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hg' : g ∈ Q₀.inertia (L₀ ≃ₐ[K] L₀) := hcon
    rw [hin, Subgroup.mem_bot] at hg'
    exact hg hg'
  choose! y hy' using hy
  let V : Subgroup (Pi1 B L) :=
    ⨅ g : L₀ ≃ₐ[K] L₀, fixElt B L ((w (jPt A K hLU (y g)) : proChart B L B) : maxUnram B L)
  refine ⟨V, ?_, fun σ hσ => ?_⟩
  · show IsOpen ((⨅ g : L₀ ≃ₐ[K] L₀, fixElt B L ((w (jPt A K hLU (y g)) : proChart B L B) : maxUnram B L) :
      Subgroup (Pi1 B L)) : Set (Pi1 B L))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun g => fixElt_isOpen B L _
  · by_contra hne
    have hσg := (Subgroup.mem_iInf.1 hσ) (resPt A K hLU (iStar w hw σ))
    apply hy' _ hne
    show jPt A K hLU (resPt A K hLU (iStar w hw σ) • y (resPt A K hLU (iStar w hw σ)) -
      y (resPt A K hLU (iStar w hw σ))) ∈ RingHom.ker w
    rw [map_sub, jPt_smul, RingHom.mem_ker, map_sub, iStar_spec, sub_eq_zero]
    exact Subtype.ext hσg

end Cont

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_SpaceFill_A_Norm =====
section

/-!
# S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`

For a pull point `w` (B3) and `ρ : π₁(A) → G_f`:
* `map_iStar_geo_le`: `ρ i_*(π₁^geo(B)) ≤ ρ(π₁^geo(A))` (B3 `iStar_mem_pi1geo`);
* `inv_conj_mem_geoB`, `inv_conj_mem_geoA`: `ρ i_*(π₁(B))` normalises `ρ i_*(π₁^geo(B))` and
  `ρ(π₁^geo(A))` (`pi1geo_normal`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB3

section Norm

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

  -- from Def_RP_EtArith_B3_Frob.lean

theorem inv_conj_mem_geoB (q : ℕ) {Gf : Type} [Group Gf] (ρ : Pi1 A K →* Gf) :
    ∀ h ∈ (ρ.comp (iStar w hw)).range, ∀ x ∈ (pi1geo B L q).map (ρ.comp (iStar w hw)),
      h⁻¹ * x * h ∈ (pi1geo B L q).map (ρ.comp (iStar w hw)) := by
  rintro _ ⟨σ, rfl⟩ _ ⟨g, hg, rfl⟩
  refine ⟨σ⁻¹ * g * σ, ?_, by simp only [map_mul, map_inv]⟩
  have h := (inferInstance : (pi1geo B L q).Normal).conj_mem g hg σ⁻¹
  -- `pi1geo_normal` from Def_RP_CurveCoh_Curve.lean
  rwa [inv_inv] at h

theorem inv_conj_mem_geoA (q : ℕ) {Gf : Type} [Group Gf] (ρ : Pi1 A K →* Gf) :
    ∀ h ∈ (ρ.comp (iStar w hw)).range, ∀ x ∈ (pi1geo A K q).map ρ,
      h⁻¹ * x * h ∈ (pi1geo A K q).map ρ := by
  rintro _ ⟨σ, rfl⟩ _ ⟨g, hg, rfl⟩
  refine ⟨(iStar w hw σ)⁻¹ * g * iStar w hw σ, ?_, by simp only [map_mul, map_inv, MonoidHom.comp_apply]⟩
  have h := (inferInstance : (pi1geo A K q).Normal).conj_mem g hg (iStar w hw σ)⁻¹
  rwa [inv_inv] at h

end Norm

end RamanujanPetersson.SpaceFillA

end


end


