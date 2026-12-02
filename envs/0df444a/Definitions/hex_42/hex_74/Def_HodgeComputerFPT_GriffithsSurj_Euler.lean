-- Prove2me | Definitions.hex_42.hex_74.Def_HodgeComputerFPT_GriffithsSurj_Euler
-- name    : HodgeComputerFPT_GriffithsSurj_Euler
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:10:32.733032+00:00
-- url     : https://prove2.me/theorems/4274745d-b8e9-571b-b17d-129e6939315a
-- title:
--   HodgeComputer definitions: GriffithsSurj Euler
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_Euler` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_41.hex_2d.Def_HodgeComputerFPT_GriffithsSurj_Poly
import Theorems.hex_09.hex_1d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_poly_a
import Theorems.hex_94.hex_d6.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_poly_b
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials

namespace FptGriffithsSurj

universe u

section PolyThinAPI

variable {K : Type u} [Field K] [CharZero K]

lemma eulerCoordS_D_homog {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    eulerCoordS (K := K) (KaehlerDifferential.D K (Poly4 K) P) = (n : K) • P :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.eulerCoordS_D_homog hP

lemma pderiv_isHomogeneous_poly {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous (n + 1)) (i : Fin 4) :
    (MvPolynomial.pderiv i P).IsHomogeneous n :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.pderiv_isHomogeneous_poly hP i

lemma pderiv_mem_homogSubZ {m : ℤ} {P : Poly4 K} (hP : P ∈ homogSubZ K m) (i : Fin 4) :
    MvPolynomial.pderiv i P ∈ homogSubZ K (m - 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.pderiv_mem_homogSubZ hP i

lemma homogProjZ_pderiv (m : ℤ) (i : Fin 4) (P : Poly4 K) :
    homogProjZ K m (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (homogProjZ K (m + 1) P) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.homogProjZ_pderiv m i P

lemma smooth_H_ne_zero {H : Poly4 K} (hH : H.IsHomogeneous 6) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) :
    H ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.smooth_H_ne_zero hH D hpow

lemma deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) : deRhamTotalDiff K (Poly4 K) z = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg hz

lemma koszulToExt_mem_exteriorPower (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    koszulToExt (K := K) f l q x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.koszulToExt_mem_exteriorPower f l q x

lemma extToKoszul_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    extToKoszul (K := K) f l q (koszulToExt (K := K) f l q x) = x :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.extToKoszul_koszulToExt f l hl q x

lemma koszulToExt_extToKoszul (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    {ω : DeRhamAlg K (Poly4 K)} (hω : ω ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)))
    (hsub : projSubset (polyBasis (K := K)) l.toFinset ω = ω) :
    koszulToExt (K := K) f l q (extToKoszul (K := K) f l q ω) = ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a.{u}.koszulToExt_extToKoszul f l hl q hω hsub

def polyDeRhamEquivKoszul (f : Fin 4 → Poly4 K) (q : ℕ) :
    deRhamModule K (Poly4 K) q ≃ₗ[Poly4 K] KoszulObj (allIdx4.map f) (Poly4 K) q where
  toFun ω := extToKoszul f allIdx4 q ω.1
  invFun x := ⟨koszulToExt f allIdx4 q x, koszulToExt_mem_exteriorPower f allIdx4 q x⟩
  left_inv ω := Subtype.ext (koszulToExt_extToKoszul f allIdx4 allIdx4_nodup q ω.2
    (by rw [allIdx4_toFinset]; exact projSubset_univ (polyBasis (K := K)) ω.1))
  right_inv x := extToKoszul_koszulToExt f allIdx4 allIdx4_nodup q x
  map_add' x y := map_add (extToKoszul f allIdx4 q) x.1 y.1
  map_smul' s x := map_smul (extToKoszul f allIdx4 q) s x.1

lemma mem_polyFormWeight_iff_any (f : Fin 4 → Poly4 K) (w : ℤ) (q : ℕ)
    (ω : deRhamModule K (Poly4 K) q) :
    ω ∈ polyFormWeight K w q ↔
      koszulAllInHomog (K := K) (w - q) (allIdx4.map f) q (extToKoszul (K := K) f allIdx4 q ω.1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.mem_polyFormWeight_iff_any f w q ω

lemma polyFormWeight_eq_bot_of_lt {w : ℤ} {q : ℕ} (hw : w < q) :
    polyFormWeight K w q = ⊥ :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.polyFormWeight_eq_bot_of_lt hw

theorem dH_wedge_exact_homog (H : Poly4 K) (hH : H.IsHomogeneous 6)
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) :
    (∀ ω : deRhamModule K (Poly4 K) 0,
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 → ω = 0) ∧
    (∀ (q : ℕ), q < 3 → ∀ (w : ℤ) (ω : deRhamModule K (Poly4 K) (q + 1)),
      ω ∈ polyFormWeight K w (q + 1) →
      ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 →
      ∃ η : deRhamModule K (Poly4 K) q,
        η ∈ polyFormWeight K (w - 6) q ∧
        ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * η.1 = ω.1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.dH_wedge_exact_homog H hH D hpow

lemma smul_const_mem_polyFormWeight {w : ℤ} {q : ℕ} {p : Poly4 K}
    (hp : p ∈ homogSubZ K (w - q)) {z : DeRhamAlg K (Poly4 K)}
    (hz_const : z ∈ constDeRhamAlg K)
    (hz_deg : z ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K))) :
    (⟨p • z, Submodule.smul_mem _ p hz_deg⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.smul_const_mem_polyFormWeight hp hz_const hz_deg

lemma deRhamDiff_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) : deRhamDiff K (Poly4 K) q ω ∈ polyFormWeight K w (q + 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.deRhamDiff_mem_polyFormWeight hω

lemma homog_smul_mem_polyFormWeight {d : ℕ} {g : Poly4 K} (hg : g.IsHomogeneous d)
    {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    g • ω ∈ polyFormWeight K (w + d) q :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.homog_smul_mem_polyFormWeight hg hω

lemma dH_wedge_mem_polyFormWeight {d : ℕ} {g : Poly4 K} (hg : g.IsHomogeneous (d + 1))
    {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q} (hω : ω ∈ polyFormWeight K w q) :
    (⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * ω.1, by
      have hm := (deRhamWedge K (Poly4 K) 1 q
        ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g), by simp⟩ ω).2
      rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈
      polyFormWeight K (w + (d + 1)) (q + 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.dH_wedge_mem_polyFormWeight hg hω

lemma eulerContrS_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) (q + 1)}
    (hω : ω ∈ polyFormWeight K w (q + 1)) :
    (⟨eulerContrS ω.1, interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) ω.2⟩ :
      deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.eulerContrS_mem_polyFormWeight hω

lemma eulerLieS_of_mem_polyFormWeight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) : eulerLieS (K := K) ω.1 = (w : K) • ω.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.eulerLieS_of_mem_polyFormWeight hω

lemma ι_polyBasis_mul_dxHatS (i j : Fin 4) :
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * ((-1 : ℤ) ^ j.1 • (dxHatS (K := K) j).1) =
      if i = j then (omega4S (K := K)).1 else 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.ι_polyBasis_mul_dxHatS i j

lemma sigmaPoly_monomial (a : Tuple) (c : K) :
    sigmaPoly K (MvPolynomial.monomial (toExp a) c) =
      ((-1 : K) ^ (a 2 + a 3)) • MvPolynomial.monomial (toExp a) c :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.sigmaPoly_monomial a c

lemma sigmaPoly_mon_of_yParity (a : Tuple) :
    sigmaPoly K (mon K a) = if yParity a = 0 then mon K a else -mon K a :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.sigmaPoly_mon_of_yParity a

lemma sigmaPoly_coeff (P : Poly4 K) (d : Fin 4 →₀ ℕ) :
    (sigmaPoly K P).coeff d = ((-1 : K) ^ (d 2 + d 3)) * P.coeff d :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.sigmaPoly_coeff P d

lemma sigmaPoly_isHomogeneous {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    (sigmaPoly K P).IsHomogeneous n :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.sigmaPoly_isHomogeneous hP

lemma sigmaPoly_homogProjZ (m : ℤ) (P : Poly4 K) :
    sigmaPoly K (homogProjZ K m P) = homogProjZ K m (sigmaPoly K P) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.sigmaPoly_homogProjZ m P

lemma sigmaPoly_eq_of_isHomogeneous_zero {P : Poly4 K} (hP : P.IsHomogeneous 0) :
    sigmaPoly K P = P :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.sigmaPoly_eq_of_isHomogeneous_zero hP

lemma deRhamAlgMap_sigmaPoly_omega4S :
    deRhamAlgMap (sigmaPoly K).toAlgHom (omega4S (K := K)).1 = (omega4S (K := K)).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.deRhamAlgMap_sigmaPoly_omega4S

lemma deRhamAlgMap_sigmaPoly_mem_weight {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q}
    (hω : ω ∈ polyFormWeight K w q) :
    deRhamMap (sigmaPoly K).toAlgHom q ω ∈ polyFormWeight K w q :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_b.{u}.deRhamAlgMap_sigmaPoly_mem_weight hω

end PolyThinAPI

section EulerDataDefs

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

/-- Localized 4-variable polynomial ring `S_H = Localization.Away H`. -/
abbrev PolyLoc (H : Poly4 K) := Localization.Away H

/-- Canonical `K`-algebra hom `S →ₐ[K] S_H`. -/
def toPolyLoc : Poly4 K →ₐ[K] PolyLoc H :=
  IsScalarTower.toAlgHom K (Poly4 K) (PolyLoc H)

omit [CharZero K] in
/-- `H` is a unit in `S_H`. -/
lemma isUnit_toPolyLoc_H : IsUnit (toPolyLoc H H) :=
  IsLocalization.Away.algebraMap_isUnit H

/-- Inverse `H⁻¹` in `S_H`. -/
def invH : PolyLoc H := (↑(isUnit_toPolyLoc_H H).unit⁻¹ : PolyLoc H)

omit [CharZero K] in
@[simp] lemma toPolyLoc_H_mul_invH : toPolyLoc H H * invH H = 1 :=
  (isUnit_toPolyLoc_H H).unit.mul_inv

omit [CharZero K] in
@[simp] lemma invH_mul_toPolyLoc_H : invH H * toPolyLoc H H = 1 :=
  (isUnit_toPolyLoc_H H).unit.inv_mul

instance polyLoc_formallyEtale : Algebra.FormallyEtale (Poly4 K) (PolyLoc H) :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := PolyLoc H) (Submonoid.powers H)

/-- Free `S_H`-basis `{dx₀, dx₁, dx₂, dx₃}` of `Ω¹_{S_H/K}` obtained by base change from `polyBasis`. -/
def locBasis : Module.Basis (Fin 4) (PolyLoc H) (KaehlerDifferential K (PolyLoc H)) :=
  ((polyBasis (K := K)).baseChange (PolyLoc H)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Poly4 K) (PolyLoc H))

/-- Localized Euler 1-form functional `φ_E : Ω¹_{S_H/K} →ₗ[S_H] S_H` sending `dx_i ↦ x_i`. -/
def eulerCoordH : KaehlerDifferential K (PolyLoc H) →ₗ[PolyLoc H] PolyLoc H :=
  (locBasis H).constr (PolyLoc H) (fun i => toPolyLoc H (MvPolynomial.X i))

omit [CharZero K] in
@[simp] lemma eulerCoordH_locBasis (i : Fin 4) :
    eulerCoordH H (locBasis H i) = toPolyLoc H (MvPolynomial.X i) := by
  rw [eulerCoordH, Module.Basis.constr_basis]

/-- Localized Euler contraction `ι_E` on `DeRhamAlg K (PolyLoc H)`. -/
def eulerContrH : DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] DeRhamAlg K (PolyLoc H) :=
  interiorContraction (eulerCoordH H)

/-- Localized Euler Lie derivative `L_E` on `DeRhamAlg K (PolyLoc H)`. -/
def eulerLieH : DeRhamAlg K (PolyLoc H) →ₗ[K] DeRhamAlg K (PolyLoc H) :=
  lieDeriv (eulerCoordH H)

/-- **Explicit Euler Homotopy Operator `κ(α) = (1/(6H)) dH ∧ α`** on `DeRhamAlg K (PolyLoc H)`! -/
def kappaH : DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] DeRhamAlg K (PolyLoc H) where
  toFun α :=
    ((6 : K)⁻¹ • invH H •
      ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α
  map_add' x y := mul_add _ x y
  map_smul' s x := by
    change _ * (s • x) = s • (_ * x)
    rw [mul_smul_comm]

include hH in
/-- **Weight `-2` Submodule `C^p = Ω^p_{S_H/K, wt=-2}`:**
forms `invH^k • loc(β)` with `β ∈ polyFormWeight K (6k - 2) p`. -/
def wtNegTwoSub (p : ℕ) : Submodule K (deRhamModule K (PolyLoc H) p) where
  carrier := { ω | ∃ (k : ℕ) (β : deRhamModule K (Poly4 K) p),
    β ∈ polyFormWeight K (6 * (k : ℤ) - 2) p ∧
    ω.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1 }
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, by
    change (0 : DeRhamAlg K (PolyLoc H)) = _
    simp⟩
  add_mem' := by
    rintro ω₁ ω₂ ⟨k₁, β₁, hβ₁, h1⟩ ⟨k₂, β₂, hβ₂, h2⟩
    have hHpow : ∀ (m : ℕ) {w : ℤ} {γ : deRhamModule K (Poly4 K) p},
        γ ∈ polyFormWeight K w p → H ^ m • γ ∈ polyFormWeight K (w + 6 * m) p := by
      intro m; induction m with
      | zero => intro w γ hγ; simpa using hγ
      | succ m' ihm =>
        intro w γ hγ
        rw [pow_succ', mul_smul]
        have h1' := homog_smul_mem_polyFormWeight hH (ihm hγ)
        rwa [show (w + 6 * (m' : ℤ)) + ((6 : ℕ) : ℤ) = w + 6 * ((m' + 1 : ℕ) : ℤ) by push_cast; ring] at h1'
    refine ⟨k₁ + k₂, H ^ k₂ • β₁ + H ^ k₁ • β₂, ?_, ?_⟩
    · refine Submodule.add_mem _ ?_ ?_
      · have := hHpow k₂ hβ₁
        rwa [show (6 * (k₁ : ℤ) - 2) + 6 * (k₂ : ℤ) = 6 * ((k₁ + k₂ : ℕ) : ℤ) - 2 by push_cast; ring] at this
      · have := hHpow k₁ hβ₂
        rwa [show (6 * (k₂ : ℤ) - 2) + 6 * (k₁ : ℤ) = 6 * ((k₁ + k₂ : ℕ) : ℤ) - 2 by push_cast; ring] at this
    · have hcancel : ∀ (a b : ℕ) (z : DeRhamAlg K (Poly4 K)),
          (invH H) ^ (a + b) • deRhamAlgMap (toPolyLoc H) (H ^ b • z) =
          (invH H) ^ a • deRhamAlgMap (toPolyLoc H) z := fun a b z => by
        rw [Algebra.smul_def (H ^ b), map_mul, deRhamAlgMap_algebraMap, map_pow (toPolyLoc H),
            ← Algebra.smul_def, smul_smul, pow_add, mul_assoc, ← mul_pow, invH_mul_toPolyLoc_H,
            one_pow, mul_one]
      change ω₁.1 + ω₂.1 = (invH H) ^ (k₁ + k₂) • deRhamAlgMap (toPolyLoc H) (H ^ k₂ • β₁.1 + H ^ k₁ • β₂.1)
      rw [h1, h2, map_add, smul_add, hcancel k₁ k₂ β₁.1, add_comm k₁ k₂, hcancel k₂ k₁ β₂.1]
  smul_mem' := by
    rintro c ω ⟨k, β, hβ, h1⟩
    refine ⟨k, c • β, Submodule.smul_mem _ c hβ, ?_⟩
    change c • ω.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (c • β.1)
    rw [h1, map_smul, smul_comm]

instance instAddCommGroupWtNegTwoSub (p : ℕ) : AddCommGroup ↥(wtNegTwoSub H hH p) :=
  Submodule.addCommGroup (wtNegTwoSub H hH p)

instance instModuleWtNegTwoSub (p : ℕ) : Module K ↥(wtNegTwoSub H hH p) :=
  Submodule.module (wtNegTwoSub H hH p)

/-- **Horizontal Euler Weight `-2` Submodule `E^p = { ω ∈ Ω^p_{S_H/K, wt=-2} | ι_E(ω) = 0 }`.** -/
def eulerSub (p : ℕ) : Submodule K (wtNegTwoSub H hH p) where
  carrier := { ω | eulerContrH H ω.1.1 = 0 }
  zero_mem' := map_zero _
  add_mem' hx hy := by
    change eulerContrH H (_ + _) = 0; rw [map_add, hx, hy, add_zero]
  smul_mem' c _ hx := by
    change eulerContrH H (c • _) = 0
    rw [← algebraMap_smul (PolyLoc H) c, map_smul, hx, smul_zero]

instance instAddCommGroupEulerSub (p : ℕ) : AddCommGroup ↥(eulerSub H hH p) :=
  Submodule.addCommGroup (eulerSub H hH p)

instance instModuleEulerSub (p : ℕ) : Module K ↥(eulerSub H hH p) :=
  Submodule.module (eulerSub H hH p)

/-- Induced `σ`-involution on `PolyLoc H = Localization.Away H` when `sigmaPoly K H = H`. -/
def sigmaPolyLoc (hHeven : sigmaPoly K H = H) : PolyLoc H ≃ₐ[K] PolyLoc H :=
  let fwd : PolyLoc H →ₐ[K] PolyLoc H :=
    IsLocalization.liftAlgHom (M := Submonoid.powers H) (S := PolyLoc H)
      (f := (toPolyLoc H).comp (sigmaPoly K).toAlgHom)
      (by
        rintro ⟨_, n, rfl⟩
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_pow, hHeven]
        exact (isUnit_toPolyLoc_H H).pow n)
  AlgEquiv.ofAlgHom fwd fwd
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers H)
      apply AlgHom.ext; intro P
      change fwd (fwd (toPolyLoc H P)) = toPolyLoc H P
      have hf : ∀ Q, fwd (toPolyLoc H Q) = toPolyLoc H (sigmaPoly K Q) := fun Q => by
        rw [IsLocalization.liftAlgHom_apply]
        exact IsLocalization.lift_eq _ Q
      rw [hf, hf, sigmaPoly_invol])
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers H)
      apply AlgHom.ext; intro P
      change fwd (fwd (toPolyLoc H P)) = toPolyLoc H P
      have hf : ∀ Q, fwd (toPolyLoc H Q) = toPolyLoc H (sigmaPoly K Q) := fun Q => by
        rw [IsLocalization.liftAlgHom_apply]
        exact IsLocalization.lift_eq _ Q
      rw [hf, hf, sigmaPoly_invol])

omit [CharZero K] in
@[simp] lemma sigmaPolyLoc_toPolyLoc (hHeven : sigmaPoly K H = H) (P : Poly4 K) :
    sigmaPolyLoc H hHeven (toPolyLoc H P) = toPolyLoc H (sigmaPoly K P) := by
  unfold sigmaPolyLoc
  rw [AlgEquiv.ofAlgHom_apply, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ P

omit [CharZero K] in
@[simp] lemma sigmaPolyLoc_invH (hHeven : sigmaPoly K H = H) :
    sigmaPolyLoc H hHeven (invH H) = invH H := by
  have h1 := congrArg (sigmaPolyLoc H hHeven) (toPolyLoc_H_mul_invH H)
  rw [map_mul, map_one, sigmaPolyLoc_toPolyLoc, hHeven] at h1
  have h2 := congrArg (invH H * ·) h1
  rwa [← mul_assoc, invH_mul_toPolyLoc_H, one_mul, mul_one] at h2

/-- Canonical `K`-algebra hom `S_H = Localization.Away H →ₐ[K] FractionRing (Poly4 K)` when `H ≠ 0`. -/
def locToFrac (hH_ne : H ≠ 0) : PolyLoc H →ₐ[K] FractionRing (Poly4 K) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers H) (S := PolyLoc H)
    (f := IsScalarTower.toAlgHom K (Poly4 K) (FractionRing (Poly4 K)))
    (by
      rintro ⟨_, n, rfl⟩
      simp only [IsScalarTower.coe_toAlgHom', map_pow]
      exact (IsUnit.mk0 _ (fun h0 => hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K))
        (h0.trans (map_zero _).symm)))).pow n)

omit [CharZero K] in
@[simp] lemma locToFrac_toPolyLoc (hH_ne : H ≠ 0) (P : Poly4 K) :
    locToFrac H hH_ne (toPolyLoc H P) = algebraMap (Poly4 K) (FractionRing (Poly4 K)) P := by
  change IsLocalization.liftAlgHom (M := Submonoid.powers H) (S := PolyLoc H) _ (toPolyLoc H P) = _
  rw [IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ P

omit [CharZero K] in
@[simp] lemma locToFrac_invH (hH_ne : H ≠ 0) :
    locToFrac H hH_ne (invH H) = (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H)⁻¹ := by
  have hH0 : algebraMap (Poly4 K) (FractionRing (Poly4 K)) H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K)) (h0.trans (map_zero _).symm))
  have h1 := congrArg (locToFrac H hH_ne) (toPolyLoc_H_mul_invH H)
  rw [map_mul, map_one, locToFrac_toPolyLoc] at h1
  exact inv_eq_of_mul_eq_one_right h1 |> Eq.symm

/-- Localized coordinate partial derivative `∂_i : PolyLoc H →ₗ[K] PolyLoc H`. -/
def locPderiv (i : Fin 4) : PolyLoc H →ₗ[K] PolyLoc H :=
  ((locBasis H).coord i).restrictScalars K |>.comp (KaehlerDifferential.D K (PolyLoc H)).toLinearMap

/-- Augmentation `DeRhamAlg K (PolyLoc H) →ₐ[PolyLoc H] PolyLoc H`. -/
def deRhamAugH : DeRhamAlg K (PolyLoc H) →ₐ[PolyLoc H] PolyLoc H :=
  ExteriorAlgebra.lift (PolyLoc H) ⟨0, fun _ => by simp⟩

omit [CharZero K] in
@[simp] lemma deRhamAugH_algebraMap (a : PolyLoc H) :
    deRhamAugH H (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) a) = a :=
  AlgHom.commutes _ a

omit [CharZero K] in
@[simp] lemma deRhamAugH_ι (ω : KaehlerDifferential K (PolyLoc H)) :
    deRhamAugH H (ExteriorAlgebra.ι (PolyLoc H) ω) = 0 := by
  simp [deRhamAugH]

/-- Extract the scalar coefficient of `ω₄ = dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃` in `DeRhamAlg K (PolyLoc H)`! -/
def topCoeffH : DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] PolyLoc H :=
  (deRhamAugH H).toLinearMap.comp
    ((interiorContraction ((locBasis H).coord 3)).comp
      ((interiorContraction ((locBasis H).coord 2)).comp
        ((interiorContraction ((locBasis H).coord 1)).comp
          (interiorContraction ((locBasis H).coord 0)))))

/-- Extract the signed coefficient `V_i` of `(-1)^i dx_{\hat i}` from a 3-form in `DeRhamAlg K (PolyLoc H)`! -/
def hatCoeffH : Fin 4 → DeRhamAlg K (PolyLoc H) →ₗ[PolyLoc H] PolyLoc H
  | ⟨0, _⟩ => (deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 3)).comp
        ((interiorContraction ((locBasis H).coord 2)).comp
          (interiorContraction ((locBasis H).coord 1))))
  | ⟨1, _⟩ => -((deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 3)).comp
        ((interiorContraction ((locBasis H).coord 2)).comp
          (interiorContraction ((locBasis H).coord 0)))))
  | ⟨2, _⟩ => (deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 3)).comp
        ((interiorContraction ((locBasis H).coord 1)).comp
          (interiorContraction ((locBasis H).coord 0))))
  | ⟨3, _⟩ => -((deRhamAugH H).toLinearMap.comp
      ((interiorContraction ((locBasis H).coord 2)).comp
        ((interiorContraction ((locBasis H).coord 1)).comp
          (interiorContraction ((locBasis H).coord 0)))))

end EulerDataDefs

/-- Bundled Part 2 core localized Euler & `σ`-commutation lemmas. -/
structure GriffithsEulerCoreProp : Prop where
  locBasis_apply : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (i : Fin 4),
    locBasis H i = KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H (MvPolynomial.X i))
  kaehlerMap_toPolyLoc_polyBasis : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (i : Fin 4),
    kaehlerMap (toPolyLoc H) (polyBasis (K := K) i) = locBasis H i
  deRhamAlgMap_toPolyLoc_injective : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K),
    H ≠ 0 → Function.Injective (deRhamAlgMap (toPolyLoc H))
  eulerContrH_deRhamAlgMap : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (x : DeRhamAlg K (Poly4 K)),
    eulerContrH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerContrS x)
  eulerLieH_deRhamAlgMap : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (x : DeRhamAlg K (Poly4 K)),
    eulerLieH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerLieS x)
  deRhamTotalDiff_invH_pow : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (k : ℕ),
    deRhamTotalDiff K (PolyLoc H) (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      -((k : K) • (invH H ^ (k + 1))) •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))
  eulerLieH_invH_pow : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (_hH : H.IsHomogeneous 6) (k : ℕ),
    eulerLieH H (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      (-6 * (k : K)) • algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)
  kappaH_mem_exteriorPower : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) {p : ℕ}
    {α : DeRhamAlg K (PolyLoc H)}, α ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H)) →
    kappaH H α ∈ ⋀[PolyLoc H]^(p + 1) (KaehlerDifferential K (PolyLoc H))
  eulerContrH_kappaH_add : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (_hH : H.IsHomogeneous 6)
    (α : DeRhamAlg K (PolyLoc H)),
    eulerContrH H (kappaH H α) + kappaH H (eulerContrH H α) = α
  twistedDiff_kappaH_total : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K)
    (α : DeRhamAlg K (PolyLoc H)),
    (deRhamTotalDiff K (PolyLoc H) (kappaH H α) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H α)) =
    -(kappaH H (deRhamTotalDiff K (PolyLoc H) α +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α)))
  twistedDiff_mem_wtNegTwoSub : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (hH : H.IsHomogeneous 6)
    {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}, ω ∈ wtNegTwoSub H hH p →
    twistedDiff (isUnit_toPolyLoc_H H) p ω ∈ wtNegTwoSub H hH (p + 1)
  eulerContrH_mem_wtNegTwoSub : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (hH : H.IsHomogeneous 6)
    {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}, ω ∈ wtNegTwoSub H hH (p + 1) →
    (⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩ :
      deRhamModule K (PolyLoc H) p) ∈ wtNegTwoSub H hH p
  kappaH_mem_wtNegTwoSub : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (hH : H.IsHomogeneous 6)
    {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}, ω ∈ wtNegTwoSub H hH p →
    (⟨kappaH H ω.1, kappaH_mem_exteriorPower H ω.2⟩ : deRhamModule K (PolyLoc H) (p + 1)) ∈
      wtNegTwoSub H hH (p + 1)
  eulerContrH_twistedDiff_add : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (hH : H.IsHomogeneous 6)
    {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}, ω ∈ wtNegTwoSub H hH (p + 1) →
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) (p + 1) ω).1 +
      (twistedDiff (isUnit_toPolyLoc_H H) p
        ⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩).1 = 0
  eulerContrH_twistedDiff_zero : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K) (hH : H.IsHomogeneous 6)
    {ω : deRhamModule K (PolyLoc H) 0}, ω ∈ wtNegTwoSub H hH 0 →
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) 0 ω).1 = 0
  exteriorPower_loc_eq_zero_of_gt_four : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K)
    {p : ℕ}, 4 < p → ∀ (ω : deRhamModule K (PolyLoc H) p), ω = 0
  eulerSub_subsingleton_of_ge_four : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K)
    (hH : H.IsHomogeneous 6) {p : ℕ}, 4 ≤ p → Subsingleton (eulerSub H hH p)
  eulerContrH_comm_sigmaPolyLoc : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K)
    (hHeven : sigmaPoly K H = H) (x : DeRhamAlg K (PolyLoc H)),
    eulerContrH H (deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom x) =
      deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom (eulerContrH H x)

end FptGriffithsSurj


