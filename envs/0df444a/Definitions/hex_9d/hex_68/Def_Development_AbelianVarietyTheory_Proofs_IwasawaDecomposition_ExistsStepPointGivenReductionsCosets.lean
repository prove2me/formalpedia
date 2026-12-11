-- Prove2me | Definitions.hex_9d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepPointGivenReductionsCosets
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepPointGivenReductionsCosets
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:23:01.742472+00:00
-- url     : https://prove2.me/theorems/9d683830-db5e-588b-829c-08d3f31a4a83
-- title:
--   Exists Step Point Given Reductions Cosets
-- statement:
--   Definitions and structural lemmas for Exists Step Point Given Reductions Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStepPointGivenReductionsCosets.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_80.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReduction
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.ChEx.TwLift
section Local
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}
end Local
end GlobalTheory.Mem.Col2.ChEx.TwLift
namespace GlobalTheory.Mem.Col2.ChEx.TwLift
section Pt
variable {X : Fields} {Pr : Primes X} {R : Ranks} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {u : Pr.Word} {j : ℕ}
end Pt
end GlobalTheory.Mem.Col2.ChEx.TwLift


