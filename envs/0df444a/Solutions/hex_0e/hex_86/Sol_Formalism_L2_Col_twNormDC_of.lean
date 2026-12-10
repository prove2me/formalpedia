-- Prove2me | solution 1 for Formalism.L2.Col.twNormDC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:11.019572+00:00
-- url     : https://prove2.me/submissions/eb487f00-7b54-4494-82d1-010a8d2f9be1

import Definitions.hex_6d.hex_5b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwNormLat
import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_4e.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainTwAll
import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Theorems.hex_94.hex_ae.Thm_Formalism_L2_Col_twNormRep
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_18.hex_b8.Thm_TwChrOne
import Theorems.hex_11.hex_a2.Thm_TwNormLat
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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {Ch sel mu cst}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (HE : UnfoldingNonvanishingDoubleCoset Ch sel mu cst m2) : TwNormDC Ch sel mu cst m2 := by
  intro i hi P hP hdeg hal h hbal _ hb hne
  obtain ⟨h', hs, hb', hnf, hpr⟩ := twNormRep (Pr := Pr) cst.sharp (i + 1) hP hdeg h hb
  exact ⟨h', hs, hb', hnf, hpr, HE i hi P hP hdeg hal h h' hbal hb hb' hs hne⟩
end Formalism.L2.Col
