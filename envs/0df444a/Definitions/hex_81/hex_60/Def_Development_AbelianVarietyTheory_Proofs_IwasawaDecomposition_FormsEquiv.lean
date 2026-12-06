-- Prove2me | Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsEquiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:51.799735+00:00
-- url     : https://prove2.me/theorems/816009de-8cc4-5d60-93b1-6dda50291ca3
-- title:
--   Forms Equiv
-- statement:
--   Definitions and structural lemmas for Forms Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsEquiv.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_ea.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDecoStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
namespace GlobalTheory.Mem.Col2.StepZero
section Gen
open _root_.Formalism.L2.Forms
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
end Gen
attribute [local instance] GlobalTheory.Mem.Col2.starE
end GlobalTheory.Mem.Col2.StepZero
end


