-- Prove2me | Definitions.hex_b6.hex_ab.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocMeas
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_LocMeas
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T17:03:34.332964+00:00
-- url     : https://prove2.me/theorems/b6abc294-8d67-5500-bdb0-a53b25e4becf
-- title:
--   Loc Meas
-- statement:
--   Definitions and structural lemmas for Loc Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocMeas.lean

import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {v : Pl F}
end GlobalTheory.ThK.Dbl.Euler
end


