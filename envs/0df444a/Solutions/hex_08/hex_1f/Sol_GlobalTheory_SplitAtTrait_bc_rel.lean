-- Prove2me | solution 1 for GlobalTheory.SplitAtTrait.bc_rel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:32:32.532924+00:00
-- url     : https://prove2.me/submissions/51c592e4-01c3-4c60-a75f-0bea9c575e6f

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_44.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphismsStatement
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumMatchLengthSymmPreimagesStatement
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusPointWithCharactersIffPullDegStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusExtensionDescentGaloisInvariantStatement
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Theorems.hex_43.hex_91.Thm_GlobalTheory_SplitAtTrait_pull_rel
import Theorems.hex_57.hex_bc.Thm_GlobalTheory_SplitAtTrait_same_rel
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_b9.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_uwIso
import Theorems.hex_75.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_polOActPull
import Theorems.hex_84.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkPullExists
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
theorem solution (hL : Laws) (h2 : Laws2) (h3 : Laws3) (h4 : Laws4) (h5 : Laws5) (h6 : Laws6) {R R' : Type} [CommRing R]
    [IsDomain R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] {I : Ideal R} {I' : Ideal R'}
    (hR : AdmBase R I) (hR' : AdmBase R' I') {f : O' →+* R} {u : R} {χ : Sp R ⟶ Y.X} {f' : O' →+* R'} {u' : R'}
    {χ' : Sp R' ⟶ Y.X} (hf : ∀ x, x ≠ 0 → IsUnit (f' x)) (hu : ¬ IsUnit u') (g : R →+* R') (hg : Function.Injective g)
    (hI : I.map g ≤ I') (e₁ : f' = g.comp f) (e₂ : u' = g u) (e₃ : χ' = spMap g ≫ χ) (W : ArcWit Y a I f u χ)
    (W' : ArcWit Y a I' f' u' χ') (y : Sp (FractionRing R') ⟶ Xo.XF c) (hy : y ≫ Y.j = jK R' ≫ χ') (e : ℕ)
    {T : Scheme.{0}} (z' : T ⟶ (thickObj R' I' e W'.t.G).left) (z : T ⟶ (thickObj R I e W.t.G).left)
    (hz₁ : z' ≫ (fstG I' e W'.t.G).left ≫ W'.m.φ = z ≫ (fstG I e W.t.G).left ≫ W.m.φ)
    (hz₂ : z' ≫ (fstG I' e W'.t.G).left ≫ W'.t.G.hom ≫ spMap g = z ≫ (fstG I e W.t.G).left ≫ W.t.G.hom) :
    z' ≫ (W'.P.U.gt e).pG.left ≫ W'.φ = z ≫ (W.P.U.gt e).pG.left ≫ W.φ ∧
      ∀ s, TorPt (W'.P.U.gt e) z' W'.e s ↔ TorPt (W.P.U.gt e) z W.e s := by
  subst e₁ e₂ e₃
  obtain ⟨W₁, hD, bc, -, hPU, hm, hxe, -, hφ₁, -, -⟩ := ArcWit.baseChange h3.cubePull hL.polBaseChange
    h4.unifBaseChange h5 (qkPullExists hL.globalFns) polOActPull hR hR' W g hg hI
  obtain ⟨ψ, hφ, -⟩ := ArcWit.uwIso W' W₁
  let z₁ : T ⟶ (thickObj R' I' e W₁.t.G).left := z' ≫ ((Over.pullback (thick R' I' e)).map ψ.hom).left
  have k₀ : ((Over.pullback (thick R' I' e)).map ψ.hom).left ≫ (fstG I' e W₁.t.G).left =
      (fstG I' e W'.t.G).left ≫ ψ.hom.left := pullback.lift_fst _ _ _
  have k₁ : z₁ ≫ (fstG I' e W₁.t.G).left = z' ≫ (fstG I' e W'.t.G).left ≫ ψ.hom.left := by
    rw [← k₀]; exact Category.assoc _ _ _
  obtain ⟨a₁, b₁⟩ := same_rel hL h2 h4 h5 h6 hR' hf hu W' W₁ y hy e z' z₁
    (by rw [reassoc_of% k₁, hφ]) (by rw [reassoc_of% k₁, Over.w ψ.hom])
  obtain ⟨a₂, b₂⟩ := pull_rel hPU e W.e W₁.e.toEquiv hxe z₁ z (by
    apply W.m.cart.1.hom_ext
    · have hm' : bc.hom.left ≫ pullback.fst W.t.G.hom (specOf g) ≫ W.m.cm.F = W₁.m.φ := by
        rw [hm, Category.assoc]
      simp only [Category.assoc]
      rw [hm', reassoc_of% k₁, hφ]; exact hz₁
    · have w₁ : bc.hom.left ≫ pullback.snd W.t.G.hom (specOf g) = W₁.t.G.hom := Over.w bc.hom
      simp only [Category.assoc]
      rw [pullback.condition, reassoc_of% w₁, reassoc_of% k₁, reassoc_of% (Over.w ψ.hom)]; exact hz₂)
  refine ⟨?_, fun s => (b₁ s).trans (b₂ s)⟩
  rw [a₁, hφ₁, ← reassoc_of% a₂]
  simp only [Category.assoc]
