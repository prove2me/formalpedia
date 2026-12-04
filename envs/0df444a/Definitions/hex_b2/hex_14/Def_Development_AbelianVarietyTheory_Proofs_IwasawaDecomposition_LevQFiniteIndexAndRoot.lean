-- Prove2me | Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:47.301151+00:00
-- url     : https://prove2.me/theorems/b2143c77-ac2e-55ef-9b9b-34646d6c940a
-- title:
--   Lev QFinite Index And Root
-- statement:
--   Definitions and structural lemmas for Lev QFinite Index And Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
namespace GlobalTheory.Mem.LevFin
section Loc
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]
end Loc
section Main
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
    {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
    {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
end Main
end GlobalTheory.Mem.LevFin


