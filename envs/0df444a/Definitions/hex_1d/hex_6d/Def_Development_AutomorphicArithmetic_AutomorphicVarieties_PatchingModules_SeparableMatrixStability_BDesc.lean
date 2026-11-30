-- Prove2me | Definitions.hex_1d.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_BDesc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_BDesc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:14.707466+00:00
-- url     : https://prove2.me/theorems/1d6d415f-cf12-5419-bdde-85e869b2cfc7
-- title:
--   BDesc
-- statement:
--   Definitions and structural lemmas for BDesc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/BDesc.lean

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_81.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
section
variable {l : ℕ} [Fact l.Prime] {L : Loc} {G G' G0 G0' : Glob l L} (g : G.Hom G') (h : G.Hom G0) (g0 : G0.Hom G0')
  (h' : G'.Hom G0') (hc : ∀ a, h'.p₀ (g.p₀ a) = g0.p₀ (h.p₀ a)) {n : ℕ} {x : NP G0.frame n} (k : Kap x)
  (ρ' : G0'.G₀ →* GL (Fin n) x.A) (hρ : ∀ a, ρ' (g0.p₀ a) = x.ρ a)
  (κ' : Fin k.g → G0'.G₀ → Matrix (Fin n) (Fin n) x.A) (hκ : ∀ j a, κ' j (g0.p₀ a) = k.κ j a)
  (X : Type) [CommRing X] [Algebra x.A X]
include hc
end


