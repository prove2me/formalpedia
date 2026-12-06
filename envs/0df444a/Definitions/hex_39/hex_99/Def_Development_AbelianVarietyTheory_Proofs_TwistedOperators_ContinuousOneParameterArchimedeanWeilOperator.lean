-- Prove2me | Definitions.hex_39.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOneParameterArchimedeanWeilOperator
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOneParameterArchimedeanWeilOperator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:47:06.977098+00:00
-- url     : https://prove2.me/theorems/3999b479-ce93-521f-b819-f65f80d99b53
-- title:
--   Continuous One Parameter Archimedean Weil Operator
-- statement:
--   Definitions and structural lemmas for Continuous One Parameter Archimedean Weil Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousOneParameterArchimedeanWeilOperator.lean

import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
noncomputable section
namespace GlobalTheory.ArchLine.OpCont
def intInd {F : Type} [Field F] [NumberField F] (κ : Type) : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ :=
  (Set.pi Set.univ fun _ : κ => (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))).indicator 1
end GlobalTheory.ArchLine.OpCont
namespace GlobalTheory.ArchLine
end GlobalTheory.ArchLine


