-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.radical_setting_second_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:27.018127+00:00
-- url     : https://prove2.me/submissions/24c94747-629f-4158-8008-c94c851e48c6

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
import Theorems.hex_c2.hex_07.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish
import Theorems.hex_54.hex_04.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_descend_left
import Theorems.hex_6c.hex_bf.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_descend_right
import Theorems.hex_2c.hex_5e.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_bound
import Theorems.hex_a8.hex_e8.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_M_eq
import Theorems.hex_b0.hex_6a.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_int_of_unimod
import Theorems.hex_39.hex_d0.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_gO
import Theorems.hex_72.hex_76.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_rank_Psi__a7d1c458ff95
import Theorems.hex_22.hex_fa.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_rank_Psi___ca2ed699eaae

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (Λ : VanishingOnXAndXPlusGluing.LatS D) (g : ℕ) {T T' : ℕ} (F : VanishingOnXAndXPlusGluing.FlS D T)
    (F' F'' : VanishingOnXAndXPlusGluing.FlS D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (W : Submodule D.host.E (hS D).V)
    (hSt : StarConj D.host.E) (hΛ : Submodule.IsLattice D.host.E Λ)
    (hUni : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) (hP : IsPair Λ F F' F'' β g)
    (hU' : HU Λ F F') (hN' : HNd F F') (hU'' : HU Λ F F'') (hN'' : HNd F F'')
    (hPos : PosX F) (hPos'' : PosX F'') (hW : WHyp D F W)
    (h1 : finrank D.host.E (Hp Λ F F') = D.R.k - 1)
    (h2 : finrank D.host.E (Hp Λ F F'') = D.R.k - 1)
    (h4 : latDet (hS D) (Mlat Λ F F' F'' β g) ^ 2 =
      latDet (hS D) (La Λ g F F') * latDet (hS D) (La Λ g F F'') /
        (latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F')) *
          latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F'')))) :
    VanishingOnXAndXPlusGluing.LatticeSpanEquality D Λ g F F' F'' β W :=
  ⟨c_M_eq hP, c_rank_Psi' hΛ hU' hN' hPos hW h1, c_rank_Psi'' hΛ hU' hN' hU'' hN'' hPos hW h2, h4,
    c_b_gO hP (c_int_of_unimod hUni), c_b_vanish hP,
    c_b_bound hSt hP hU' hU'' hPos hPos'' W (by rw [← hW.1]; exact le_sup_left),
    c_b_descend_left hU' hN' W, c_b_descend_right hP hU'' hN'' W⟩
end Formalism.MainNotions.LatticeGluingRadicals
