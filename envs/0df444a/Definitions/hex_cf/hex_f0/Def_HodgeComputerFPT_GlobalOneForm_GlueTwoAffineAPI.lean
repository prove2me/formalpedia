-- Prove2me | Definitions.hex_cf.hex_f0.Def_HodgeComputerFPT_GlobalOneForm_GlueTwoAffineAPI
-- name    : HodgeComputerFPT_GlobalOneForm_GlueTwoAffineAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:23:21.025622+00:00
-- url     : https://prove2.me/theorems/cff02a34-0e05-577f-8d86-ae1ebabbabbc
-- title:
--   HodgeComputer definitions: GlobalOneForm GlueTwoAffineAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_GlueTwoAffineAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_65.hex_31.Def_HodgeComputerFPT_GlobalOneForm_GlueTwoAffine
import Theorems.hex_9b.hex_29.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_glue

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

lemma isLocalization_away_of_dvr_irreducible {D L : Type} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field L] [Algebra D L] [IsFractionRing D L]
    {ϖ : D} (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ L :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.isLocalization_away_of_dvr_irreducible hϖ

lemma isLocalization_away_integralClosure_of_clear {A B M : Type}
    [CommRing A] [CommRing B] [CommRing M]
    [Algebra A B] [Algebra A M] [Algebra B M] [IsScalarTower A B M]
    (s : A) (hs_unit : IsUnit (algebraMap A B s))
    (hclear : ∀ b : B, ∃ N : ℕ, ∃ a : A, algebraMap A B s ^ N * b = algebraMap A B a) :
    let IA := integralClosure A M
    let IB := integralClosure B M
    let inc : IA →+* IB :=
      { toFun := fun x => ⟨x.1, x.2.tower_top (R := A)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra IA IB := inc.toAlgebra
    IsLocalization.Away (⟨algebraMap A M s, isIntegral_algebraMap⟩ : IA) IB :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.isLocalization_away_integralClosure_of_clear s hs_unit hclear

lemma laurent_clear_T {D : Type} [CommRing D] (b : D[T;T⁻¹]) :
    ∃ N : ℕ, ∃ a : D[X], (LaurentPolynomial.T (1 : ℤ) : D[T;T⁻¹]) ^ N * b = Polynomial.toLaurent a :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.laurent_clear_T b

lemma laurent_clear_Tinv {K D : Type} [CommRing K] [CommRing D] [Algebra K D] (b : D[T;T⁻¹]) :
    ∃ N : ℕ, ∃ a : D[X],
      (LaurentPolynomial.T (-1 : ℤ) : D[T;T⁻¹]) ^ N * b = FptCech.toLaurentInvAlgHom K D a :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.laurent_clear_Tinv b

lemma poly_clear_away {D L : Type} [CommRing D] [CommRing L] [Algebra D L]
    {ϖ : D} [IsLocalization.Away ϖ L] (p : L[X]) :
    ∃ N : ℕ, ∃ a : D[X], Polynomial.C (algebraMap D L ϖ) ^ N * p = Polynomial.map (algebraMap D L) a :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.poly_clear_away p

lemma laurent_clear_away {K D L : Type} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L]
    {ϖ : D} [IsLocalization.Away ϖ L] (b : L[T;T⁻¹]) :
    ∃ N : ℕ, ∃ a : D[T;T⁻¹],
      (LaurentPolynomial.C (algebraMap D L ϖ) : L[T;T⁻¹]) ^ N * b =
        FptCech.laurentBaseChangeAlgHom K D L a :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.laurent_clear_away b

namespace GlueTwoAffineData

variable {K : Type} [CommRing K] (G : GlueTwoAffineData K)

instance isSeparated_sX : IsSeparated G.sX :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.isSeparated_sX G

instance isSeparated_scheme : G.scheme.IsSeparated := ⟨by
  have : IsSeparated (G.sX ≫ Limits.terminal.from (Spec (CommRingCat.of K))) := inferInstance
  rwa [Subsingleton.elim (G.sX ≫ Limits.terminal.from (Spec (CommRingCat.of K)))
    (Limits.terminal.from G.scheme)] at this⟩

lemma secEquiv01_res_left (x : HodgeComputer.CechDeRham.Sec G.sX G.U₀) :
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX inf_le_left x) = G.inc₀ (G.secEquiv0 x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.secEquiv01_res_left G x

lemma secEquiv01_res_right (x : HodgeComputer.CechDeRham.Sec G.sX G.U₁) :
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX inf_le_right x) = G.inc₁ (G.secEquiv1 x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.secEquiv01_res_right G x

lemma secEquiv0_globalSecOfPair (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁) :
    G.secEquiv0 (HodgeComputer.CechDeRham.secRes G.sX le_top (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = ϖ₀ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.secEquiv0_globalSecOfPair G ϖ₀ ϖ₁ hϖ

lemma secEquiv1_globalSecOfPair (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁) :
    G.secEquiv1 (HodgeComputer.CechDeRham.secRes G.sX le_top (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = ϖ₁ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.secEquiv1_globalSecOfPair G ϖ₀ ϖ₁ hϖ

lemma secEquiv01_globalSecOfPair (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁) :
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX (le_top : G.U₀ ⊓ G.U₁ ≤ ⊤) (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = G.inc₀ ϖ₀ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.secEquiv01_globalSecOfPair G ϖ₀ ϖ₁ hϖ

lemma secEquivBasicOpenAway_pullback {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (r : Γ(X, ⊤)) {V : X.Opens} (hV : IsAffineOpen V)
    {B BL : Type} [CommRing B] [CommRing BL] [Algebra K B] [Algebra K BL]
    (eV : HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B) (incL : B →ₐ[K] BL)
    (hloc : @IsLocalization.Away B _ (eV (HodgeComputer.CechDeRham.secRes sX le_top r)) BL _ incL.toRingHom.toAlgebra)
    (x : HodgeComputer.CechDeRham.Sec sX V) :
    secEquivBasicOpenAway sX r hV eV incL hloc
      (HodgeComputer.CechDeRham.secPullback (f := (X.basicOpen r).ι) (sX := (X.basicOpen r).ι ≫ sX) (sY := sX) rfl
        (U := V) (V := (X.basicOpen r).ι ⁻¹ᵁ V) le_rfl x) =
      incL (eV x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.secEquivBasicOpenAway_pullback sX r hV eV incL hloc x

lemma secEquivBasicOpenAway_res {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (r : Γ(X, ⊤)) {U V : X.Opens} (hVU : V ≤ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {B B' BL B'L : Type} [CommRing B] [CommRing B'] [CommRing BL] [CommRing B'L]
    [Algebra K B] [Algebra K B'] [Algebra K BL] [Algebra K B'L]
    (eU : HodgeComputer.CechDeRham.Sec sX U ≃ₐ[K] B) (eV : HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B')
    (inc : B →ₐ[K] B') (hres : ∀ x, eV (HodgeComputer.CechDeRham.secRes sX hVU x) = inc (eU x))
    (incL : B →ₐ[K] BL) (incL' : B' →ₐ[K] B'L) (jL : BL →ₐ[K] B'L)
    (hjL : ∀ b, jL (incL b) = incL' (inc b))
    (hlocU : @IsLocalization.Away B _ (eU (HodgeComputer.CechDeRham.secRes sX le_top r)) BL _ incL.toRingHom.toAlgebra)
    (hlocV : @IsLocalization.Away B' _ (eV (HodgeComputer.CechDeRham.secRes sX le_top r)) B'L _ incL'.toRingHom.toAlgebra)
    (x : HodgeComputer.CechDeRham.Sec ((X.basicOpen r).ι ≫ sX) ((X.basicOpen r).ι ⁻¹ᵁ U)) :
    secEquivBasicOpenAway sX r hV eV incL' hlocV
      (HodgeComputer.CechDeRham.secRes ((X.basicOpen r).ι ≫ sX) (fun _ hx => hVU hx) x) =
      jL (secEquivBasicOpenAway sX r hU eU incL hlocU x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_glue.secEquivBasicOpenAway_res sX r hVU hU hV eU eV inc hres incL incL' jL hjL hlocU hlocV x

end GlueTwoAffineData

end FptGlobalOneForm


