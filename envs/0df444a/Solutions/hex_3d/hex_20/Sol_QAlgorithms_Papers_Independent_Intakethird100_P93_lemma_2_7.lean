-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:15:09.01694+00:00
-- url     : https://prove2.me/submissions/85237aed-67fd-4d76-b3d5-331b2b2657ad

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

open scoped Topology

universe u

namespace QAlgorithms.Papers.Independent.Intakethird100.P93


variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

theorem lemma_2_7 {X : Type u} [TopologicalSpace X] (B : Bispace C X) :
    (∃ e : RightUnitTensor C B ≃ₜ X,
      (∀ x g, e (Quot.mk _ (x, g)) = B.right.act x g) ∧
      (∀ x g k, e (Quot.mk _ (x, g * k)) =
        B.right.act (e (Quot.mk _ (x, g))) k) ∧
      (∀ x g, B.psi (e (Quot.mk _ (x, g))) = B.psi x * C.t g)) ∧
    (∃ e : LeftUnitTensor C B ≃ₜ X,
      (∀ g x, e (Quot.mk _ (g, x)) = inducedLeft C B g x) ∧
      (∀ g x k, e (Quot.mk _ (g, B.right.act x k)) =
        B.right.act (e (Quot.mk _ (g, x))) k) ∧
      (∀ g x, B.psi (e (Quot.mk _ (g, x))) = C.t g * B.psi x)) ∧
    (∃ e : DualTensor C B ≃ₜ G,
      (∀ x y, inducedLeft C B (e (Quot.mk _ (x, y))) y = x) ∧
      (∀ x y k, e (Quot.mk _ (x, inducedLeft C B k⁻¹ y)) =
        e (Quot.mk _ (x, y)) * k) ∧
      (∀ x y, C.t (e (Quot.mk _ (x, y))) = B.psi x * (B.psi y)⁻¹)) := by
  classical
  -- facts about the induced left action (as in lemma_2_3)
  have hsymmAlpha : ∀ (h : H) (g : G), ((C.alpha h).symm) g = C.alpha h⁻¹ g := by
    intro h g
    have hinv : (C.alpha h) * (C.alpha h⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : (C.alpha h) (C.alpha h⁻¹ g) = g := by
      have := congrFun (congrArg DFunLike.coe hinv) g
      simpa [MulAut.mul_apply] using this
    have hinj := (C.alpha h).injective
    apply hinj
    rw [MulEquiv.apply_symm_apply]
    exact h2.symm
  have hcomm : ∀ (g : G) (x : X) (k : G),
      inducedLeft C B g (B.right.act x k) = B.right.act (inducedLeft C B g x) k := by
    intro g x k
    have hpsi : B.psi (B.right.act x k) = B.psi x * C.t k := B.equivariant x k
    set a := C.alpha (B.psi x) with ha
    set u := a.symm g with hu
    have hau : a u = g := MulEquiv.apply_symm_apply a g
    have hb : C.alpha (B.psi x * C.t k) (k⁻¹ * u * k) = g := by
      have hpeif : C.alpha (C.t k) (k⁻¹ * u * k) = u := by
        rw [C.peiffer k (k⁻¹ * u * k)]; group
      have hmul : C.alpha (B.psi x * C.t k) = C.alpha (B.psi x) * C.alpha (C.t k) :=
        map_mul (C.alpha) _ _
      rw [hmul]
      show (C.alpha (B.psi x) * C.alpha (C.t k)) (k⁻¹ * u * k) = g
      rw [MulAut.mul_apply, hpeif]
      exact hau
    have hw : (C.alpha (B.psi (B.right.act x k))).symm g = k⁻¹ * u * k := by
      rw [hpsi, ← hb, MulEquiv.symm_apply_apply]
    unfold inducedLeft
    rw [hw]
    rw [B.right.act_mul, B.right.act_mul]
    rw [hu, ha]
    group
  have hcontIL : Continuous (fun z : G × X => inducedLeft C B z.1 z.2) := by
    have hcont_alpha : Continuous (fun z : G × X => C.alpha ((B.psi z.2)⁻¹) z.1) := by
      have h1 : Continuous (fun z : G × X => ((B.psi z.2)⁻¹, z.1)) := by
        exact (continuous_inv.comp (B.psi.continuous.comp continuous_snd)).prodMk continuous_fst
      exact C.continuous_alpha.comp h1
    have hfun : (fun z : G × X => inducedLeft C B z.1 z.2)
        = (fun z : G × X => B.right.act z.2 (C.alpha ((B.psi z.2)⁻¹) z.1)) := by
      funext ⟨g, x⟩
      unfold inducedLeft
      rw [hsymmAlpha]
    rw [hfun]
    exact B.right.continuous_act.comp (continuous_snd.prodMk hcont_alpha)
  have hIL_one : ∀ x : X, inducedLeft C B 1 x = x := by
    intro x
    unfold inducedLeft
    simp [B.right.act_one]
  have hIL_mul : ∀ (g k : G) (x : X),
      inducedLeft C B (g * k) x = inducedLeft C B g (inducedLeft C B k x) := by
    intro g k x
    have h1 : inducedLeft C B g (inducedLeft C B k x)
        = B.right.act (inducedLeft C B g x) ((C.alpha (B.psi x)).symm k) := hcomm g x _
    rw [h1]
    unfold inducedLeft
    rw [map_mul, B.right.act_mul]
  have hpsiIL : ∀ (g : G) (x : X), B.psi (inducedLeft C B g x) = C.t g * B.psi x := by
    intro g x
    have ht : C.t ((C.alpha (B.psi x)).symm g) = (B.psi x)⁻¹ * C.t g * B.psi x := by
      rw [hsymmAlpha, C.boundary_action]
      simp
    unfold inducedLeft
    rw [B.equivariant, ht]
    group
  -- torsor chart at a fixed basepoint
  set x0 : X := Classical.choice B.torsor.1 with hx0def
  obtain ⟨eB, heB⟩ := B.torsor.2 x0
  have hsymmAct : ∀ (x : X) (g : G), eB.symm (B.right.act x g) = eB.symm x * g := by
    intro x g
    have hx_eq : x = B.right.act x0 (eB.symm x) := by
      rw [← heB]; exact (Homeomorph.apply_symm_apply eB x).symm
    have harg : B.right.act x g = B.right.act x0 (eB.symm x * g) := by
      conv_lhs => rw [hx_eq]
      rw [B.right.act_mul]
    have h := congrArg eB.symm harg
    rw [← heB] at h
    simpa using h
  have hact_inj : ∀ (y : X) (g1 g2 : G),
      B.right.act y g1 = B.right.act y g2 → g1 = g2 := by
    intro y g1 g2 h
    have hy : y = B.right.act x0 (eB.symm y) := by
      rw [← heB]; exact (Homeomorph.apply_symm_apply eB y).symm
    have h2 : eB (eB.symm y * g1) = eB (eB.symm y * g2) := by
      rw [heB, heB, ← B.right.act_mul, ← B.right.act_mul, ← hy]
      exact h
    have h3 := eB.injective h2
    exact mul_left_cancel h3
  have hIL_inj : ∀ (g1 g2 : G) (y : X),
      inducedLeft C B g1 y = inducedLeft C B g2 y → g1 = g2 := by
    intro g1 g2 y h
    unfold inducedLeft at h
    have h2 := hact_inj y _ _ h
    exact (C.alpha (B.psi y)).symm.injective h2
  refine ⟨?_, ?_, ?_⟩
  · -- RightUnitTensor ≃ₜ X
    set F1 : X × G → X := fun z => B.right.act z.1 z.2 with hF1
    have hF1respect : ∀ a b : X × G,
        (∃ k : G, b.1 = B.right.act a.1 k ∧ b.2 = k⁻¹ * a.2) → F1 a = F1 b := by
      rintro ⟨xa, ga⟩ ⟨xb, gb⟩ ⟨k, hk1, hk2⟩
      dsimp only at hk1 hk2
      show B.right.act xa ga = B.right.act xb gb
      rw [hk1, hk2, B.right.act_mul]
      congr 1
      group
    set F1q : RightUnitTensor C B → X := Quot.lift F1 hF1respect with hF1q
    have hF1q_class : ∀ x g, F1q (Quot.mk _ (x, g)) = B.right.act x g := fun x g => rfl
    have hF1cont : Continuous F1q := by
      have hcontF : Continuous F1 :=
        B.right.continuous_act.comp (continuous_fst.prodMk continuous_snd)
      exact continuous_quot_lift hF1respect hcontF
    set G1 : X → RightUnitTensor C B := fun y => Quot.mk _ (x0, eB.symm y) with hG1
    have hG1cont : Continuous G1 :=
      continuous_quot_mk.comp (continuous_const.prodMk eB.symm.continuous)
    refine ⟨{ toFun := F1q, invFun := G1,
              left_inv := ?_, right_inv := ?_,
              continuous_toFun := hF1cont, continuous_invFun := hG1cont }, ?_, ?_, ?_⟩
    · intro q
      induction q using Quot.inductionOn with
      | _ a =>
        obtain ⟨xa, ga⟩ := a
        show G1 (F1q (Quot.mk _ (xa, ga))) = Quot.mk _ (xa, ga)
        rw [hF1q_class, hG1]
        show Quot.mk _ (x0, eB.symm (B.right.act xa ga)) = Quot.mk _ (xa, ga)
        rw [hsymmAct]
        apply Quot.sound
        refine ⟨eB.symm xa, ?_, ?_⟩
        · have hx : xa = B.right.act x0 (eB.symm xa) := by
            rw [← heB]; exact (Homeomorph.apply_symm_apply eB xa).symm
          exact hx
        · group
    · intro y
      show F1q (G1 y) = y
      rw [hG1]
      show F1q (Quot.mk _ (x0, eB.symm y)) = y
      rw [hF1q_class, ← heB]
      exact Homeomorph.apply_symm_apply eB y
    · intro x g; exact hF1q_class x g
    · intro x g k
      show F1q (Quot.mk _ (x, g * k)) = B.right.act (F1q (Quot.mk _ (x, g))) k
      rw [hF1q_class, hF1q_class, B.right.act_mul]
    · intro x g
      show B.psi (F1q (Quot.mk _ (x, g))) = B.psi x * C.t g
      rw [hF1q_class, B.equivariant]
  · -- LeftUnitTensor ≃ₜ X
    set F2 : G × X → X := fun z => inducedLeft C B z.1 z.2 with hF2
    have hF2respect : ∀ a b : G × X,
        (∃ k : G, b.1 = a.1 * k ∧ b.2 = inducedLeft C B k⁻¹ a.2) → F2 a = F2 b := by
      rintro ⟨ga, xa⟩ ⟨gb, xb⟩ ⟨k, hk1, hk2⟩
      dsimp only at hk1 hk2
      show inducedLeft C B ga xa = inducedLeft C B gb xb
      rw [hk1, hk2, ← hIL_mul (ga * k) k⁻¹ xa, show (ga * k) * k⁻¹ = ga from by group]
    set F2q : LeftUnitTensor C B → X := Quot.lift F2 hF2respect with hF2q
    have hF2q_class : ∀ g x, F2q (Quot.mk _ (g, x)) = inducedLeft C B g x := fun g x => rfl
    have hF2cont : Continuous F2q := continuous_quot_lift hF2respect hcontIL
    set gOf : X → G := fun y => C.alpha (B.psi x0) (eB.symm y) with hgOf
    have hgOf_cont : Continuous gOf :=
      C.continuous_alpha.comp (continuous_const.prodMk eB.symm.continuous)
    have hgOf_IL : ∀ y, inducedLeft C B (gOf y) x0 = y := by
      intro y
      show inducedLeft C B (C.alpha (B.psi x0) (eB.symm y)) x0 = y
      unfold inducedLeft
      rw [MulEquiv.symm_apply_apply, ← heB]
      exact Homeomorph.apply_symm_apply eB y
    set G2 : X → LeftUnitTensor C B := fun y => Quot.mk _ (gOf y, x0) with hG2
    have hG2cont : Continuous G2 :=
      continuous_quot_mk.comp (hgOf_cont.prodMk continuous_const)
    refine ⟨{ toFun := F2q, invFun := G2,
              left_inv := ?_, right_inv := ?_,
              continuous_toFun := hF2cont, continuous_invFun := hG2cont }, ?_, ?_, ?_⟩
    · intro q
      induction q using Quot.inductionOn with
      | _ a =>
        obtain ⟨ga, xa⟩ := a
        show G2 (F2q (Quot.mk _ (ga, xa))) = Quot.mk _ (ga, xa)
        rw [hF2q_class, hG2]
        show Quot.mk _ (gOf (inducedLeft C B ga xa), x0) = Quot.mk _ (ga, xa)
        apply Quot.sound
        set k : G := (gOf (inducedLeft C B ga xa))⁻¹ * ga with hk
        refine ⟨k, ?_, ?_⟩
        · show ga = gOf (inducedLeft C B ga xa) * k
          rw [hk]; group
        · show xa = inducedLeft C B k⁻¹ x0
          have hkinv : k⁻¹ = ga⁻¹ * gOf (inducedLeft C B ga xa) := by
            rw [hk, mul_inv_rev, inv_inv]
          rw [hkinv, hIL_mul, hgOf_IL, ← hIL_mul, inv_mul_cancel, hIL_one]
    · intro y
      show F2q (G2 y) = y
      rw [hG2]
      show F2q (Quot.mk _ (gOf y, x0)) = y
      rw [hF2q_class, hgOf_IL]
    · intro g x; exact hF2q_class g x
    · intro g x k
      show F2q (Quot.mk _ (g, B.right.act x k)) =
        B.right.act (F2q (Quot.mk _ (g, x))) k
      rw [hF2q_class, hF2q_class]
      exact hcomm g x k
    · intro g x
      show B.psi (F2q (Quot.mk _ (g, x))) = C.t g * B.psi x
      rw [hF2q_class, hpsiIL]
  · -- DualTensor ≃ₜ G
    set F3 : X × X → G :=
      fun z => C.alpha (B.psi z.2) ((eB.symm z.2)⁻¹ * eB.symm z.1) with hF3
    have hF3_IL : ∀ x y, inducedLeft C B (F3 (x, y)) y = x := by
      intro x y
      unfold inducedLeft
      show B.right.act y ((C.alpha (B.psi y)).symm (F3 (x, y))) = x
      have hF3val : F3 (x, y) = C.alpha (B.psi y) ((eB.symm y)⁻¹ * eB.symm x) := rfl
      rw [hF3val, MulEquiv.symm_apply_apply]
      have hy : y = B.right.act x0 (eB.symm y) := by
        rw [← heB]; exact (Homeomorph.apply_symm_apply eB y).symm
      have hx : x = B.right.act x0 (eB.symm x) := by
        rw [← heB]; exact (Homeomorph.apply_symm_apply eB x).symm
      have hsymm_y : eB.symm (B.right.act x0 (eB.symm y)) = eB.symm y := by
        rw [← heB, Homeomorph.symm_apply_apply]
      have hstep : B.right.act y ((eB.symm y)⁻¹ * eB.symm x) =
          B.right.act x0 (eB.symm y * ((eB.symm y)⁻¹ * eB.symm x)) := by
        conv_lhs => rw [hy, hsymm_y]
        exact B.right.act_mul x0 (eB.symm y) ((eB.symm y)⁻¹ * eB.symm x)
      rw [hstep]
      have harg : eB.symm y * ((eB.symm y)⁻¹ * eB.symm x) = eB.symm x := by group
      rw [harg, ← hx]
    have ht_symm : ∀ z : X, C.t (eB.symm z) = (B.psi x0)⁻¹ * B.psi z := by
      intro z
      have h : B.psi z = B.psi x0 * C.t (eB.symm z) := by
        have hz : z = B.right.act x0 (eB.symm z) := by
          rw [← heB]; exact (Homeomorph.apply_symm_apply eB z).symm
        conv_lhs => rw [hz]
        exact B.equivariant x0 (eB.symm z)
      have h2 : (B.psi x0)⁻¹ * B.psi z = C.t (eB.symm z) := by
        rw [h]; group
      exact h2.symm
    have hF3_t : ∀ x y, C.t (F3 (x, y)) = B.psi x * (B.psi y)⁻¹ := by
      intro x y
      have hF3val : F3 (x, y) = C.alpha (B.psi y) ((eB.symm y)⁻¹ * eB.symm x) := rfl
      rw [hF3val, C.boundary_action, map_mul, map_inv, ht_symm, ht_symm]
      group
    have hkey : ∀ (h : H) (w k : G),
        C.alpha (h * C.t k) (k⁻¹ * w * k) = C.alpha h w := by
      intro h w k
      have hmul : C.alpha (h * C.t k) = C.alpha h * C.alpha (C.t k) := map_mul (C.alpha) _ _
      rw [hmul]
      show (C.alpha h * C.alpha (C.t k)) (k⁻¹ * w * k) = C.alpha h w
      rw [MulAut.mul_apply, C.peiffer k (k⁻¹ * w * k)]
      congr 1
      group
    have hF3respect : ∀ a b : X × X,
        (∃ k : G, b.1 = B.right.act a.1 k ∧ b.2 = B.right.act a.2 k) → F3 a = F3 b := by
      rintro ⟨xa, ya⟩ ⟨xb, yb⟩ ⟨k, hk1, hk2⟩
      dsimp only at hk1 hk2
      have hpsy : B.psi yb = B.psi ya * C.t k := by rw [hk2]; exact B.equivariant ya k
      have hw : (eB.symm yb)⁻¹ * eB.symm xb =
          k⁻¹ * ((eB.symm ya)⁻¹ * eB.symm xa) * k := by
        rw [hk1, hk2, hsymmAct, hsymmAct]; group
      show C.alpha (B.psi ya) ((eB.symm ya)⁻¹ * eB.symm xa) =
        C.alpha (B.psi yb) ((eB.symm yb)⁻¹ * eB.symm xb)
      rw [hpsy, hw, hkey]
    set F3q : DualTensor C B → G := Quot.lift F3 hF3respect with hF3q
    have hF3q_class : ∀ x y, F3q (Quot.mk _ (x, y)) = F3 (x, y) := fun x y => rfl
    have hF3cont : Continuous F3q := by
      have hcontF : Continuous F3 := by
        rw [hF3]
        exact C.continuous_alpha.comp
          ((B.psi.continuous.comp continuous_snd).prodMk
            ((continuous_inv.comp (eB.symm.continuous.comp continuous_snd)).mul
              (eB.symm.continuous.comp continuous_fst)))
      exact continuous_quot_lift hF3respect hcontF
    set G3 : G → DualTensor C B :=
      fun g => Quot.mk _ (inducedLeft C B g x0, x0) with hG3
    have hG3cont : Continuous G3 := by
      have h1 : Continuous (fun g : G => inducedLeft C B g x0) :=
        hcontIL.comp (continuous_id.prodMk continuous_const)
      exact continuous_quot_mk.comp (h1.prodMk continuous_const)
    have hF3G3 : ∀ g, F3 (inducedLeft C B g x0, x0) = g := by
      intro g
      apply hIL_inj (y := x0)
      rw [hF3_IL]
    refine ⟨{ toFun := F3q, invFun := G3,
              left_inv := ?_, right_inv := ?_,
              continuous_toFun := hF3cont, continuous_invFun := hG3cont }, ?_, ?_, ?_⟩
    · intro q
      induction q using Quot.inductionOn with
      | _ a =>
        obtain ⟨x, y⟩ := a
        show G3 (F3q (Quot.mk _ (x, y))) = Quot.mk _ (x, y)
        rw [hF3q_class, hG3]
        show Quot.mk _ (inducedLeft C B (F3 (x, y)) x0, x0) = Quot.mk _ (x, y)
        apply Quot.sound
        refine ⟨eB.symm y, ?_, ?_⟩
        · have h1 : B.right.act (inducedLeft C B (F3 (x, y)) x0) (eB.symm y) =
              inducedLeft C B (F3 (x, y)) (B.right.act x0 (eB.symm y)) := (hcomm _ x0 _).symm
          have h2 : B.right.act x0 (eB.symm y) = y := by rw [← heB]; exact Homeomorph.apply_symm_apply eB y
          rw [h2, hF3_IL] at h1
          exact h1.symm
        · have h2 : B.right.act x0 (eB.symm y) = y := by rw [← heB]; exact Homeomorph.apply_symm_apply eB y
          exact h2.symm
    · intro g
      show F3q (G3 g) = g
      rw [hG3]
      show F3q (Quot.mk _ (inducedLeft C B g x0, x0)) = g
      rw [hF3q_class, hF3G3]
    · intro x y
      show inducedLeft C B (F3q (Quot.mk _ (x, y))) y = x
      rw [hF3q_class, hF3_IL]
    · intro x y k
      show F3q (Quot.mk _ (x, inducedLeft C B k⁻¹ y)) = F3q (Quot.mk _ (x, y)) * k
      rw [hF3q_class, hF3q_class]
      apply hIL_inj (y := inducedLeft C B k⁻¹ y)
      have htmp : inducedLeft C B (F3 (x, y) * k) (inducedLeft C B k⁻¹ y) =
          inducedLeft C B (F3 (x, y)) y := by
        rw [← hIL_mul (F3 (x, y) * k) k⁻¹ y, show (F3 (x, y) * k) * k⁻¹ = F3 (x, y) from by group]
      rw [hF3_IL, htmp, hF3_IL]
    · intro x y
      show C.t (F3q (Quot.mk _ (x, y))) = B.psi x * (B.psi y)⁻¹
      rw [hF3q_class, hF3_t]

theorem lemma_2_7_aux {X : Type u} [TopologicalSpace X] (B : Bispace C X) :
    (∃ e : RightUnitTensor C B ≃ₜ X,
      (∀ x g, e (Quot.mk _ (x, g)) = B.right.act x g) ∧
      (∀ x g k, e (Quot.mk _ (x, g * k)) =
        B.right.act (e (Quot.mk _ (x, g))) k) ∧
      (∀ x g, B.psi (e (Quot.mk _ (x, g))) = B.psi x * C.t g)) ∧
    (∃ e : LeftUnitTensor C B ≃ₜ X,
      (∀ g x, e (Quot.mk _ (g, x)) = inducedLeft C B g x) ∧
      (∀ g x k, e (Quot.mk _ (g, B.right.act x k)) =
        B.right.act (e (Quot.mk _ (g, x))) k) ∧
      (∀ g x, B.psi (e (Quot.mk _ (g, x))) = C.t g * B.psi x)) ∧
    (∃ e : DualTensor C B ≃ₜ G,
      (∀ x y, inducedLeft C B (e (Quot.mk _ (x, y))) y = x) ∧
      (∀ x y k, e (Quot.mk _ (x, inducedLeft C B k⁻¹ y)) =
        e (Quot.mk _ (x, y)) * k) ∧
      (∀ x y, C.t (e (Quot.mk _ (x, y))) = B.psi x * (B.psi y)⁻¹)) :=
  lemma_2_7 C B

end QAlgorithms.Papers.Independent.Intakethird100.P93

theorem solution {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : QAlgorithms.Papers.Independent.Intakethird100.P93.CrossedModule G H)
    {X : Type u} [TopologicalSpace X]
    (B : QAlgorithms.Papers.Independent.Intakethird100.P93.Bispace C X) :
    (∃ e : QAlgorithms.Papers.Independent.Intakethird100.P93.RightUnitTensor C B ≃ₜ X,
      (∀ x g, e (Quot.mk _ (x, g)) = B.right.act x g) ∧
      (∀ x g k, e (Quot.mk _ (x, g * k)) =
        B.right.act (e (Quot.mk _ (x, g))) k) ∧
      (∀ x g, B.psi (e (Quot.mk _ (x, g))) = B.psi x * C.t g)) ∧
    (∃ e : QAlgorithms.Papers.Independent.Intakethird100.P93.LeftUnitTensor C B ≃ₜ X,
      (∀ g x, e (Quot.mk _ (g, x)) = QAlgorithms.Papers.Independent.Intakethird100.P93.inducedLeft C B g x) ∧
      (∀ g x k, e (Quot.mk _ (g, B.right.act x k)) =
        B.right.act (e (Quot.mk _ (g, x))) k) ∧
      (∀ g x, B.psi (e (Quot.mk _ (g, x))) = C.t g * B.psi x)) ∧
    (∃ e : QAlgorithms.Papers.Independent.Intakethird100.P93.DualTensor C B ≃ₜ G,
      (∀ x y, QAlgorithms.Papers.Independent.Intakethird100.P93.inducedLeft C B (e (Quot.mk _ (x, y))) y = x) ∧
      (∀ x y k, e (Quot.mk _ (x, QAlgorithms.Papers.Independent.Intakethird100.P93.inducedLeft C B k⁻¹ y)) =
        e (Quot.mk _ (x, y)) * k) ∧
      (∀ x y, C.t (e (Quot.mk _ (x, y))) = B.psi x * (B.psi y)⁻¹)) :=
  QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_7 C B
