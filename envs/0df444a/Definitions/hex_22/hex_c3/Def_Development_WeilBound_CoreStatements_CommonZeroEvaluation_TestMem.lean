-- Prove2me | Definitions.hex_22.hex_c3.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_TestMem
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_TestMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:43:02.887984+00:00
-- url     : https://prove2.me/theorems/22c39957-b869-5d95-8185-1fca665ed752
-- title:
--   Test Mem
-- statement:
--   Definitions and structural lemmas for Test Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/TestMem.lean

import Mathlib
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace ModelDimension.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
def evAlg {K S Ω L : Type} [Field K] [CommRing S] [Algebra K S] [CommRing Ω] [Algebra K Ω] [CommRing L] [Algebra K L]
    (φ : S →ₐ[K] Ω) (A : Subring Ω) (hA : ∀ r, φ r ∈ A) (ev : A →+* L)
    (hc : ∀ (a : K) (h : algebraMap K Ω a ∈ A), ev ⟨_, h⟩ = algebraMap K L a) : S →ₐ[K] L :=
  { ev.comp (φ.toRingHom.codRestrict A hA) with
    commutes' := fun a => by
      have h : algebraMap K Ω a ∈ A := by rw [← φ.commutes]; exact hA _
      rw [← hc a h]
      exact congrArg ev (Subtype.ext (φ.commutes a)) }
end ModelDimension.Spread


