-- Prove2me | solution 1 for WeilConjectures.Etale.affineCurve_H2_mu_subsingleton_of_divisible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:34:55.31415+00:00
-- url     : https://prove2.me/submissions/54eb5a04-cd06-4c74-b66d-7b6b40b6b792

import Mathlib
import Definitions.hex_74.hex_9a.Def_WeilConjectures_Etale_CurveMu
import Theorems.hex_16.hex_59.Thm_WeilConjectures_Etale_affineCurve_pic_divisible
import Theorems.hex_9f.hex_db.Thm_WeilConjectures_Etale_kummer_long_exact_affine_curve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineCurve_H2_mu_subsingleton_of_divisible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- $H^2(X,\mu_n)=0$ for an affine smooth curve -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    Subsingleton ((mu X n).H 2) := by
  obtain ⟨e⟩ := (WeilConjectures.Etale.kummer_long_exact_affine_curve c n hn).2.1
  have hdiv := WeilConjectures.Etale.affineCurve_pic_divisible c n (NeZero.ne n) hn
  have hq : Subsingleton ((Gm X).H 1 ⧸ (nsmulAddMonoidHom (α := (Gm X).H 1) n).range) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨a', ha⟩ := hdiv a
    obtain ⟨b', hb⟩ := hdiv b
    rw [(QuotientAddGroup.eq_zero_iff a).2 (AddMonoidHom.mem_range.2 ⟨a', ha⟩),
      (QuotientAddGroup.eq_zero_iff b).2 (AddMonoidHom.mem_range.2 ⟨b', hb⟩)]
  exact e.symm.injective.subsingleton
end

end
