-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.separated_generators_of_hasReducedNullFold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:07.044555+00:00
-- url     : https://prove2.me/submissions/4e889ff8-e439-4a0c-bb73-247072723ef4

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Theorems.hex_2f.hex_f3.Thm_MarshallHall_GeneralGrushko_exists_separated_generators_of_euler_bound
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_4d.hex_ae.Thm_MarshallHall_GeneralGrushko_reducedTupleRose_isGenerating
import Theorems.hex_1a.hex_7b.Thm_MarshallHall_GeneralGrushko_reducedTupleRose_weaklyConnected
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_67.hex_74.Thm_MarshallHall_GeneralGrushko_roseAllArrow_card_le_euler
import Theorems.hex_54.hex_1a.Thm_MarshallHall_GeneralGrushko_rose_allArrow_reverse_ne
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (hred : HasReducedNullFold (G := G) (H := H)) :
    HasSeparatedReduction (G := G) (H := H) := by
  have hP : ∀ k : ℕ,
      ∀ (V : Type) [Fintype V] [qV : Quiver.{0, 0} V]
        [hV : HasInvolutiveReverse V]
        [hHom : ∀ a b : V, Fintype (@Quiver.Hom V qV a b)]
        (n : ℕ) (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n),
        Fintype.card V = k →
        ReverseFree (V := V) → M.IsGenerating → M.WeaklyConnected →
        Fintype.card (AllArrow (V := V)) ≤
          2 * (n + Fintype.card V - 1) →
        ∃ s : Fin n → Sum G H,
          Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro V hFV qV hV hHom n M hcard hfree hgen hconn hEuler
        by_cases hone : Fintype.card V = 1
        · exact exists_separated_generators_of_euler_bound M hfree hgen
            hone hEuler
        · have hpos : 0 < Fintype.card V := by
            exact Fintype.card_pos_iff.mpr ⟨M.base⟩
          have htwo : 1 < Fintype.card V := by omega
          obtain ⟨U, hFU, qU, hU, hHomU, hpack⟩ :=
            hred n V M hfree hgen hconn hEuler htwo
          obtain ⟨N, hcardN, hfreeN, hgenN, hconnN, hEulerN⟩ := hpack
          letI : Fintype U := hFU
          letI : Quiver.{0, 0} U := qU
          letI : HasInvolutiveReverse U := hU
          letI (a b : U) : Fintype (a ⟶ b) := hHomU a b
          have hcard' : Fintype.card U < k := by
            simpa [hcard] using hcardN
          exact ih (V := U) (Fintype.card U) hcard' n N rfl
            hfreeN hgenN hconnN hEulerN
  intro n x hx
  let V : Type := RoseVertex (fun i =>
    binaryReducedLetters (G := G) (H := H) (x i))
  letI : Fintype V := by
    dsimp [V]
    infer_instance
  letI : Quiver V := by
    dsimp [V]
    exact roseQuiver (fun i =>
      binaryReducedLetters (G := G) (H := H) (x i))
  letI : HasInvolutiveReverse V := by
    dsimp [V]
    exact roseHasReverse (fun i =>
      binaryReducedLetters (G := G) (H := H) (x i))
  letI (a b : V) : Fintype (a ⟶ b) := by
    dsimp [V]
    exact roseHomFintype _ _ _
  let M : MarkedBinaryGraph (G := G) (H := H) (V := V) n :=
    reducedTupleRose x
  have hMgen : M.IsGenerating := by
    dsimp [M]
    exact reducedTupleRose_isGenerating x hx
  have hMconn : M.WeaklyConnected := by
    dsimp [M]
    exact reducedTupleRose_weaklyConnected x
  have hMfree : ReverseFree (V := V) := by
    intro e
    dsimp [V] at e ⊢
    exact rose_allArrow_reverse_ne _ e
  have hMEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1) := by
    dsimp [V]
    exact roseAllArrow_card_le_euler
      (fun i => binaryReducedLetters (G := G) (H := H) (x i))
  exact hP (Fintype.card V) V n M rfl hMfree hMgen hMconn hMEuler
end MarshallHall.GeneralGrushko
