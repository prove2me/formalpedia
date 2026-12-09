-- Prove2me | Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
-- name    : Formalism_LocalToGlobal_Columns_ChainLawTw
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T00:12:39.563752+00:00
-- url     : https://prove2.me/theorems/71256c63-a091-5f2d-95a6-672d108aaf77
-- title:
--   Chain Law Tw
-- statement:
--   Definitions and structural lemmas for Chain Law Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawTw.lean

import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section TwG
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
end TwG
section TopG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end TopG
section TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
end TopLaw
section TwIdx
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {G : ChGlob X R.m} {m2 : ℕ}
end TwIdx
section TwTop
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {G : ChGlob X R.m} {m2 : ℕ}
  {Λt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs} {Θt : ∀ j, LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K))}
end TwTop
end Formalism.L2.Col


