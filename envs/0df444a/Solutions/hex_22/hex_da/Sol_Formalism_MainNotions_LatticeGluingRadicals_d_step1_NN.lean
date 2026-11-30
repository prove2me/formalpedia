-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_step1_NN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:07.565785+00:00
-- url     : https://prove2.me/submissions/38a59112-af90-4677-9899-16134d49a4ca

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
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_ab.hex_8b.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le_orth_Xplus
import Theorems.hex_32.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le
import Theorems.hex_ec.hex_d7.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_le_lp
import Theorems.hex_d0.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_NN_of_int
import Theorems.hex_86.hex_a3.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_BLat
import Theorems.hex_bd.hex_cd.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_prime
import Theorems.hex_8b.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_of_div
import Theorems.hex_b6.hex_d6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_Mplus
import Theorems.hex_20.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_UU
import Theorems.hex_a8.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_TermHyp_hNd
import Theorems.hex_19.hex_1f.Thm_Formalism_MainNotions_LatticeGluingRadicals_local_lift_at_prime
import Theorems.hex_f7.hex_17.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_sg_comp
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (H : d_TermHyp Λ g F F') (P : HeightOneSpectrum (𝓞 E)) {al al' : E}
    (hZ : (al, al') ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (E × E))) {y y' : S.V}
    (hy : y ∈ Ylift Λ F F') (hy' : y' ∈ Ylift' Λ F F') (h : SgRel F F' y y' al al') :
    d_NN Λ g F F' P 0 0 y y' := by
  obtain ⟨u₀, hu₀, w, hw, w', hw', e0⟩ := local_lift_at_prime H P hZ
  obtain ⟨x, hx, x', hx', e⟩ := (d_sg_comp H).1 h
  have hXU := a_X_le H.hU
  have hYY : (y - x + w) - (y' + x' - w') = u₀ := by
    have e1 : (y - x + w) - (y' + x' - w') = (y - y') - x - x' + w + w' := by abel
    rw [e1, e, e0]
    abel
  have hYo : y - x + w ∈ orth S (Xplus F) :=
    add_mem (sub_mem hy.2 (a_X_le_orth_Xplus F hx)) (a_X_le_orth_Xplus F hw)
  have hYo' : y' + x' - w' ∈ orth S (Xplus F') :=
    sub_mem (add_mem hy'.2 (a_X_le_orth_Xplus F' hx')) (a_X_le_orth_Xplus F' hw')
  have hu : (y - x + w) - (y' + x' - w') ∈ d_lp P (Ideal.span {(g : 𝓞 E)} • Λ) := by
    rw [hYY]; exact hu₀
  refine d_NN_of_int H.lat H.glue H.hNd P (Y := y - x + w) (Y' := y' + x' - w')
    (add_mem (sub_mem hy.1 (hXU.1 hx)) (hXU.1 hw)) ?_ hu ?_ ?_
  · refine d_int_BLat H.gen P ?_ ?_
    · intro hgP ξ hξ
      exact d_int_Mplus H.unim H.zt H.g0 H.fix H.zΛ P hgP hYo hYo' hu ξ hξ
    · intro _
      refine d_int_UU P ?_ ?_ ?_ ?_
      · intro m hm
        rw [(a_mem_orth _ _).1 hYo m (Submodule.mem_sup_left hm.2)]
        exact d_PInt_zero P
      · rw [H.zt, (a_mem_orth _ _).1 hYo _
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))]
        exact d_PInt_zero P
      · intro m hm
        exact d_PInt_of_div H.g0 (d_int_prime H.unim P H.g0 hYo' hu (Submodule.mem_sup_left hm.2)
          (d_le_lp _ _ hm.1))
      · rw [H.zt']
        exact d_PInt_of_div H.g0 (d_int_prime H.unim P H.g0 hYo' hu
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) (d_le_lp _ _ H.zΛ'))
  · have e1 : y + (0 : E) • F.fl.z - (y - x + w) = x - w := by rw [zero_smul]; abel
    rw [e1]; exact sub_mem hx hw
  · have e1 : y' + (0 : E) • F'.fl.z - (y' + x' - w') = w' - x' := by rw [zero_smul]; abel
    rw [e1]; exact sub_mem hw' hx'
end Formalism.MainNotions.LatticeGluingRadicals
