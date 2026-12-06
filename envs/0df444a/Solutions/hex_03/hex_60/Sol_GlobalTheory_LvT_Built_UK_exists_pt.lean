-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:25:02.744859+00:00
-- url     : https://prove2.me/submissions/d942054e-f453-47e5-af75-66b46138de95

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.UK
theorem _root_.solution {b : (B.I.S i).β} (d : (B.I.S i).D b) {p : M.Pt} (h : p.1 = (R.pt b d).1) :
    ∃ d', (sp.off b).r d' d ∧ p = R.pt b d' := by
  obtain ⟨ζ, b₁, d₁, rfl⟩ := R.surj p
  obtain rfl := R.idx ζ b₁ b d₁ d h
  obtain ⟨g, h1, h2, h3⟩ := (R.fst ζ b₁ d₁ d).1 h
  exact ⟨_, h3, (R.inj ζ b₁ d₁ _).2 ⟨g, h1, h2, rfl⟩⟩
end GlobalTheory.LvT.Built.UK
