-- Prove2me | Definitions.hex_5a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIffRead
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIffRead
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:36:49.998892+00:00
-- url     : https://prove2.me/theorems/5aff892a-a3db-555c-82ed-fbfd299229a6
-- title:
--   Mem Iff Read
-- statement:
--   Definitions and structural lemmas for Mem Iff Read, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIffRead.lean

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianStepLevelOfChartFormsLevel
import Definitions.hex_16.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChain
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepBeforeClNonempty
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TypeRead
section Read
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {u : B.Word} {j : ℕ} {Ch : Type} {chOf : (I.stp u I.mu0 j).Cl → Ch}
  {Lb : Ch → Submodule (𝓞 B.host.E) (Fin (B.R.N j) → B.host.E)} {U : Ch → Subgroup (GA B (B.R.N j))} {chi : ∀ β, U β →* ℂˣ}
  {y : (I.stp u I.mu0 j).Cl → GA B (B.R.N j)} {st : ∀ c, (I.stp u I.mu0 j).Stab c → GL (Fin (B.R.N j)) B.host.E}
  {k : Ch → GA B (B.R.N j)}
end Read
end GlobalTheory.Mem.Col2.TypeRead
namespace GlobalTheory.Mem.Col2.TypeRead
section Put
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
end Put
end GlobalTheory.Mem.Col2.TypeRead
namespace GlobalTheory.Mem.Col2.TypeRead
section Coset
variable {X : Fields} {Pr : Primes X} {R : Ranks} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ}
def cvec (p : PtAt R sel mu cst u j) (P : rowSG Pr sel mu) : Fin (R.N j) → 𝓞 X.E ⧸ P.1.asIdeal :=
  redV P.1 ((qOf P.1 : X.E) • Classical.epsilon fun z => z ∈ cosetIn p P)
end Coset
end GlobalTheory.Mem.Col2.TypeRead
namespace GlobalTheory.Mem.Col2.TypeRead
section Fix
variable {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
end Fix
end GlobalTheory.Mem.Col2.TypeRead
end


