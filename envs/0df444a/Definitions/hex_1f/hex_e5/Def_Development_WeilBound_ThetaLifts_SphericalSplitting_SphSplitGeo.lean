-- Prove2me | Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
-- name    : Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:42:30.633126+00:00
-- url     : https://prove2.me/theorems/1fe5c69f-4783-5b2e-b342-3961f6fd457a
-- title:
--   Sph Split Geo
-- statement:
--   Definitions and structural lemmas for Sph Split Geo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalSplitting/SphSplitGeo.lean

import Definitions.hex_44.hex_97.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphSplitOf
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
import Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KCoinvOfNarrow
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph.SplitPl
open scoped Matrix Topology
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
  GlobalTheory.SplitFlip PositivityTheory.KCo
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
open GlobalTheory.CompanionTheory.KCoNarrow
end PositivityTheory.Sph.SplitPl
namespace PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
end PositivityTheory.Sph
end


