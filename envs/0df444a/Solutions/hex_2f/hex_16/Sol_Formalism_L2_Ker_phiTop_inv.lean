-- Prove2me | solution 1 for Formalism.L2.Ker.phiTop_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:13:00.963591+00:00
-- url     : https://prove2.me/submissions/a7a5e45b-0896-443c-a195-ec7471c2db9d

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_64.hex_37.Thm_Formalism_L2_Ker_phiG_invB
import Theorems.hex_12.hex_1e.Thm_Formalism_L2_Ker_phiGS_invB
import Theorems.hex_c7.hex_0b.Thm_Formalism_L2_Ker_phiQ_invB
import Theorems.hex_eb.hex_43.Thm_Formalism_L2_Ker_cOf_topB
import Theorems.hex_4e.hex_9b.Thm_Formalism_L2_Ker_cols_topB
import Theorems.hex_78.hex_8c.Thm_Formalism_L2_Ker_qOf_memB
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace Formalism.L2.Ker
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) : TopInvAt Ch sel mu cst m2 := by
  intro w y z hz
  unfold PhiTop
  split_ifs with h1 h2
  · exact phiGS_invB _ _ (qOf_pos w.1).ne' (qOf_memB w.1) _ _ _ _ _ _ _ _ (cOf_topB hm) (cols_topB hm) y z hz
  · exact phiG_invB _ _ (qOf_pos w.1).ne' (qOf_memB w.1) _ _ _ _ _ _ _ _ (cOf_topB hm) (cols_topB hm) y z hz
  · exact phiQ_invB (qOf_pos w.1).ne' (qOf_memB w.1) _ _ _ _ _ _ (cOf_topB hm) y z hz
end Formalism.L2.Ker
