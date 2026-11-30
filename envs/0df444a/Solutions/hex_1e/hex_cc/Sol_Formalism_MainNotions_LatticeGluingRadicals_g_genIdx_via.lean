-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_genIdx_via
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:47:03.685472+00:00
-- url     : https://prove2.me/submissions/6152ae50-b583-4240-92d2-eff5bd6e83b8

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_12.hex_4e.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_len_ne_top
import Theorems.hex_9a.hex_56.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fms
import Theorems.hex_74.hex_ef.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Psi_eq
import Theorems.hex_52.hex_66.Thm_Formalism_HermitianLatticesTheory_indexBasic_lidx_via


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {A B D : Submodule (𝓞 E) S.V} (hA : A.FG) (hB : B.FG) (hDA : D ≤ A) (hDB : D ≤ B)
    (cA : g_Comm A D) (cB : g_Comm B D) :
    genIdx S A B = (g_idx A D : ℝ) / (g_idx B D : ℝ) := by
  rw [← g_Psi_eq A D hA cA hDA, ← g_Psi_eq B D hB cB hDB]
  unfold g_Psi
  rw [← finprod_div_distrib (g_fms A D cA) (g_fms B D cB)]
  unfold genIdx genIdxH
  congr 1
  funext P
  have hN : ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ≠ 0 := by
    have : Ideal.absNorm P.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact P.ne_bot
    exact_mod_cast this
  rw [indexBasic_lidx_via P.asIdeal A B D hDA hDB (g_len_ne_top _ hA cA) (g_len_ne_top _ hB cB),
    zpow_sub₀ hN, zpow_natCast, zpow_natCast]
end Formalism.MainNotions.LatticeGluingRadicals
