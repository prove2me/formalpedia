-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_multAt_sub_eq_count_76a42c7d59db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:43.540978+00:00
-- url     : https://prove2.me/submissions/b429dd54-f55b-4d90-ac51-5d9700432250

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Theorems.hex_5c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_length_loc_rel_15cef6bf7719
import Theorems.hex_a6.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_mPrimeFiltration
import Theorems.hex_cf.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_colon_chain
import Theorems.hex_1c.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_length_loc_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {J₁ J₂ : Ideal (MRing ι)} (hJ₁ : IsMultiHomogIdeal J₁) (hle : J₂ ≤ J₁)
    {N : ℕ} {F : Fin (N + 1) → Ideal (MRing ι)} {f : Fin N → MRing ι} {q : Fin N → Ideal (MRing ι)}
    (h0 : F 0 = J₂) (hlast : F (Fin.last N) = J₁)
    (hj : ∀ j : Fin N, F j.succ = F j.castSucc ⊔ Ideal.span {f j} ∧ (q j).IsPrime ∧
      ∀ g, g ∈ q j ↔ g * f j ∈ F j.castSucc)
    {W : Ideal (MRing ι)} (hW : W ∈ J₂.minimalPrimes) :
    ((multAt J₂ W : ℕ) : ℤ) - (multAt J₁ W : ℕ) = ∑ j, if q j = W then 1 else 0 := by
  classical
  have hWp : W.IsPrime := hW.1.1
  have hmin : ∀ (I : Ideal (MRing ι)), I.IsPrime → J₂ ≤ I → I ≤ W → I = W :=
    fun I hI hJI hIW => le_antisymm hIW (hW.2 ⟨hI, hJI⟩ hIW)
  obtain ⟨N', F', f', c', q', h0', hlast', hj'⟩ := exists_mPrimeFiltration J₁ hJ₁
  have hq' : ∀ j, J₁ ≤ q' j := le_colon_chain h0' fun j => ⟨(hj' j).2.1, (hj' j).2.2.2.2⟩
  have hq : ∀ j, J₂ ≤ q j := le_colon_chain h0 fun j => ⟨(hj j).1, (hj j).2.2⟩
  have e1 := length_loc_chain W N' F' f' q' hlast'
    (fun j => ⟨(hj' j).2.1, (hj' j).2.2.1, (hj' j).2.2.2.2⟩)
    (fun j h => hmin _ (hj' j).2.2.1 (hle.trans (hq' j)) h)
  have e2 := length_loc_rel W N F f q hj (fun j h => hmin _ (hj j).2.1 (hq j) h)
  rw [h0', ← hlast] at e1
  rw [e1, h0] at e2
  unfold multAt
  rw [dif_pos hWp, dif_pos hWp, e2, ← hlast, e1, ← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel
