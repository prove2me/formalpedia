-- Prove2me | Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:30:55.641324+00:00
-- url     : https://prove2.me/theorems/fb80f6f0-2b61-5e94-b815-3f4f2315cb00
-- title:
--   Exists Smul Mem Of Eig
-- statement:
--   Definitions and structural lemmas for Exists Smul Mem Of Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemOfEig.lean

import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights TensorProduct
def intLift {E L : Type} [Field E] [Field L] (σ : 𝓞 E →+* L) : 𝓞 E →+* 𝓞 L where
  toFun a := ⟨σ a, map_isIntegral_int σ (RingOfIntegers.isIntegral a)⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' a b := Subtype.ext (map_mul σ a b)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' a b := Subtype.ext (map_add σ a b)
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V) (ρM : 𝓞 E →+* Module.End (𝓞 L) A.Bq.carrier)
end LevelTowerAlt


