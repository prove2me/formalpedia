-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.separated_generators_of_hasSafeNullFold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:32:32.682609+00:00
-- url     : https://prove2.me/submissions/b7a82881-5b02-4f91-98b3-5e89a64d1165

import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Theorems.hex_33.hex_fa.Thm_MarshallHall_GeneralGrushko_safe_null_fold_step
import Theorems.hex_2f.hex_f3.Thm_MarshallHall_GeneralGrushko_exists_separated_generators_of_euler_bound
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_4d.hex_ae.Thm_MarshallHall_GeneralGrushko_reducedTupleRose_isGenerating
import Theorems.hex_1a.hex_7b.Thm_MarshallHall_GeneralGrushko_reducedTupleRose_weaklyConnected
import Theorems.hex_67.hex_74.Thm_MarshallHall_GeneralGrushko_roseAllArrow_card_le_euler
import Theorems.hex_54.hex_1a.Thm_MarshallHall_GeneralGrushko_rose_allArrow_reverse_ne
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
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
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (hsafe : HasSafeNullFold (G := G) (H := H)) :
    HasSeparatedReduction (G := G) (H := H) := by
  have hP : ∀ k : ℕ,
      ∀ (V : Type) [Fintype V] [qV : Quiver.{0, 0} V]
        [hV : HasInvolutiveReverse V]
        [hHom : ∀ a b : V, Fintype (a ⟶ b)]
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
          obtain ⟨v, hv, p, hp, c, e, q, hpq, hq⟩ :=
            hsafe n V M hfree hgen hconn hEuler htwo
          have hdecomp : ∃ c : Symmetrify V,
              ∃ e : @Quiver.Hom (Symmetrify V)
                (@Quiver.symmetrifyQuiver V qV)
                (show Symmetrify V from M.base) c,
              ∃ q : @Quiver.Path (Symmetrify V)
                (@Quiver.symmetrifyQuiver V qV) c
                (show Symmetrify V from v),
                p = e.toPath.comp q ∧
                  foldSymmPathAvoid (symmOrientedArrow e) q :=
            ⟨c, e, q, hpq, hq⟩
          obtain ⟨e₀, ha, q', hq', hgen', hconn', hEuler', hcard',
              hfree'⟩ := safe_null_fold_step
            (G := G) (H := H) (V := V) (qV := qV) (v := v)
            M hfree hgen hconn hEuler
            hv p hp hdecomp
          letI : Fintype (foldVertex M.base v) := foldVertexFintype _ _
          letI : Quiver.{0, 0} (foldVertex M.base v) :=
            foldQuiver (a := M.base) (b := v) e₀
          letI : HasInvolutiveReverse (foldVertex M.base v) :=
            foldHasReverse (a := M.base) (b := v) e₀
          letI (x y : foldVertex M.base v) : Fintype (x ⟶ y) :=
            foldQuiverHomFintype e₀ x y
          have hcard'' : Fintype.card (foldVertex M.base v) < k := by
            simpa [hcard] using hcard'
          exact ih (V := foldVertex M.base v)
            (Fintype.card (foldVertex M.base v)) hcard'' n
            (foldedMarkedGraphSymm (a := M.base) (b := v)
              M e₀ ha q' hq') rfl hfree' hgen' hconn' hEuler'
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
