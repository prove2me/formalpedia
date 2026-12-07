-- Prove2me | solution 1 for GlobalTheory.TrueGeo.IndScale.unitAt_constFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:44:46.723967+00:00
-- url     : https://prove2.me/submissions/5ed1f187-8b13-443c-8056-048745792190

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_17.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.IndScale
variable {k K : Type} [Field k] [Field K] {Z : Scheme.{0}} [IsIntegral Z] (p : Z ⟶ Sp k)
namespace GlobalTheory.TrueGeo.IndScale
theorem _root_.solution (x : Z) {a : k} (ha : a ≠ 0) : UnitAt x (Cartier.constFn p a) :=
  unitAt_fnOf (U := ⊤) (x := x) trivial trivial (ha.isUnit.map (algX p ⊤)).unit
end GlobalTheory.TrueGeo.IndScale
