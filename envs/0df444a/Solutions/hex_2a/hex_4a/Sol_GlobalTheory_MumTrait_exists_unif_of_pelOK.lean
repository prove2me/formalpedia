-- Prove2me | solution 1 for GlobalTheory.MumTrait.exists_unif_of_pelOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:24.706973+00:00
-- url     : https://prove2.me/submissions/1b7dbb0d-6069-4044-b362-12f44df6b550

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PartOneOfSemistableReductionPadicPolarized
import Definitions.hex_ca.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicField
import Definitions.hex_1f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrLocalFiniteExtensionStatement
import Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArcDatumRecoveringUnitaryDataCompleteDVRStatement
import Definitions.hex_97.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisGenericUnitaryUniforStatement
import Definitions.hex_e5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointArcDataAtUniformiserCompleteDVRStatement
import Definitions.hex_01.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordUniformisationUnitaryTypeTrait
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_6b.hex_f7.Thm_GlobalTheory_SS_semistableReductionSt
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_T_exists_arcDatum_recovering_unitaryData_completeDVR
import Theorems.hex_25.hex_17.Thm_GlobalTheory_T_exists_complete_dvr_local_finite_extension
import Theorems.hex_c5.hex_34.Thm_GlobalTheory_T_exists_point_arcData_at_uniformiser_completeDVR
import Theorems.hex_a0.hex_12.Thm_GlobalTheory_T_lineBundleSymmetryHypothesis_generic_unitary_uniformised
import Theorems.hex_29.hex_83.Thm_GlobalTheory_partI_of_semistableReduction
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.MumTrait
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.LN.CDvr R → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dm : Datum H) (D : DegData R (maximalIdeal R)) [Module (𝓞 E) D.toPre.X] (o : letI := H.starRing; D.toPre.OAct (𝓞 E)), Nontrivial D.toPre.X → PelOK Dm D.toPre o → ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsLocalRing R₁) (ρ : R →+* R₁) (D₁ : DegData R₁ (maximalIdeal R₁)) (G : Over (Sp R₁)) (_ : GrpObj G) (_ : IsCommMonObj G) (A : PolAV (Sp (FractionRing R₁))), GlobalTheory.LN.CDvr R₁ ∧ Function.Injective ρ ∧ ρ.Finite ∧ Nonempty (IsPullDeg ρ D.toPre D₁.toPre) ∧ IsSemiAbelian G ∧ Nonempty (Unif (maximalIdeal R₁) D₁ A G) ∧ (letI := A.isAb.comm; GlobalTheory.ZH.HypS A.A A.L) := by
  intro R _ _ _ hR E _ _ _ H Dm D _ o hX hP
  obtain ⟨p, hp, W₀, hW, i, V₁, _, _, _, ρ₁, b₁, hV₁, hρ₁, hf₁, hl₁, hb₁⟩ := GlobalTheory.T.exists_complete_dvr_local_finite_extension R hR E H
  have hpq : 1 ≤ Dm.p + Dm.q := by have := hP.2.1; omega
  let Xo : ∀ l : Level H, Moduli Dm l := fun l => (GlobalTheory.Moduli.moduli_scheme_exists E H Dm l hpq).some
  obtain ⟨Y, hY, -⟩ := (GlobalTheory.partI_of_semistableReduction GlobalTheory.SS.semistableReductionSt).2 E H Dm hpq Xo
  have hFour := ((hY p W₀ hp hW).2 i).2.2
  obtain ⟨V, _, _, _, ρ, b, ϖ, a, hV, hρi, hρf, hϖ, hmatch⟩ := GlobalTheory.T.exists_arcDatum_recovering_unitaryData_completeDVR R hR E H Dm D o hX hP i.l i.c _ (i.c.V W₀).subtype
    Subtype.val_injective V₁ ρ₁ b₁ hV₁ hρ₁ hf₁ hl₁ hb₁
  obtain ⟨y, hy⟩ := GlobalTheory.T.exists_point_arcData_at_uniformiser_completeDVR E H Dm i.l (Xo i.l) i.c _ _ (Y p W₀ hp hW i) hFour V hV b ϖ a hϖ
  obtain ⟨t, -, P, hpull⟩ := hmatch (Xo i.l) (Y p W₀ hp hW i) y hy
  exact ⟨V, _, _, _, ρ, P.D, t.G, inferInstance, inferInstance, P.A, hV, hρi, hρf, hpull, t.semi, ⟨P.U⟩,
    GlobalTheory.T.lineBundleSymmetryHypothesis_generic_unitary_uniformised V (maximalIdeal V) E H t P⟩
end GlobalTheory.MumTrait
