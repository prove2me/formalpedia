-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.a_gramNondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:40:46.740322+00:00
-- url     : https://prove2.me/submissions/63541a55-cea7-4a7b-9a87-1d5eb4f5f697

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
import Theorems.hex_9a.hex_fe.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_gram_det
import Theorems.hex_76.hex_cc.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_gramNondeg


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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (hG : Gval F F' ≠ 0) :
    LinearIndependent E (Sum.elim (frame F) (frame F')) ∧
      finrank E (Submodule.span E (Set.range (Sum.elim (frame F) (frame F')))) =
        Fintype.card (Fin (r + 1) ⊕ Fin (r + 1)) ∧
      (∀ x ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
        (∀ y ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
          S.hT.flip y x = 0) → x = 0) ∧
      (∀ x ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
        (∀ y ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
          S.hT.flip x y = 0) → x = 0) :=
  Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.gramNondeg E S.V (Fin (r + 1) ⊕ Fin (r + 1)) (starRingEnd E) S.hT.flip
    (Sum.elim (frame F) (frame F'))
    (by rw [a_gram_det]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hG)
end Formalism.MainNotions.LatticeGluingRadicals
