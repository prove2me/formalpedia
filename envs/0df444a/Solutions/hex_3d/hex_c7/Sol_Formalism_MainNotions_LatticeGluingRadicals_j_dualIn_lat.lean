-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_dualIn_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:06:11.921609+00:00
-- url     : https://prove2.me/submissions/2928f8c7-14b8-4ce5-b13b-579463b52e48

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
import Theorems.hex_f1.hex_4f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hU_symm
import Theorems.hex_ac.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_hU_nondeg
import Theorems.hex_03.hex_a2.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_map
import Theorems.hex_f4.hex_bd.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_comap_lattice
import Theorems.hex_2a.hex_c4.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dualIn_eq
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice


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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {M : Submodule (𝓞 E) S.V} (hM : M.FG)
    (hU : spanE S M ⊓ orth S (spanE S M) = ⊥) :
    (dualIn S M).FG ∧ spanE S (dualIn S M) = spanE S M := by
  have hL := g_comap_lattice (U := spanE S M) hM rfl
  have hd := (Formalism.HermitianLatticesTheory.dualLattice (𝓞 E) E (spanE S M) (g_hU S (spanE S M)) (g_hU_symm _)
    (g_hU_nondeg _ hU) i_star_int _ hL).1
  rw [g_dualIn_eq (U := spanE S M) rfl]
  refine ⟨hd.fg.map _, ?_⟩
  rw [g_span_map, hd.span_eq_top, Submodule.map_top, Submodule.range_subtype]
end Formalism.MainNotions.LatticeGluingRadicals
