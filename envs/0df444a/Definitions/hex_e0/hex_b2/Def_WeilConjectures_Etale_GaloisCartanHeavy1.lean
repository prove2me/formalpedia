-- Prove2me | Definitions.hex_e0.hex_b2.Def_WeilConjectures_Etale_GaloisCartanHeavy1
-- name    : WeilConjectures_Etale_GaloisCartanHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:39.068155+00:00
-- url     : https://prove2.me/theorems/e0b221fc-d862-5147-a5b3-8f17ef118f43
-- title:
--   $\mathbb G_m$ is Čech-acyclic for Galois coverings when norms are surjective
-- statement:
--   Let $C$ be a class of fields stable under finite extensions and such that, for every cyclic Galois extension $L/K$ with $K\in C$, every nonzero element of $K$ is a norm from $L$ (`NormClass C`). If $K\in C$, then $\mathbb G_m$ on $(\operatorname{Spec}K)_{ét}$ is Čech-acyclic for the Galois Cartan data (`cechAcyclicFor_Gm`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 10.9 (tag 03F9): vanishing of higher Čech cohomology on a cofinal system of coverings implies vanishing of cohomology, p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_2b.hex_e8.Thm_WeilConjectures_Etale_GaloisCech_cechAcyclic_Gm
import Definitions.hex_90.hex_fe.Def_WeilConjectures_Etale_GaloisCartan

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\mathbb G_m$ is Čech-acyclic for Galois coverings when norms are surjective -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian

namespace WeilConjectures.Etale.GaloisCech

open WeilConjectures.GaloisCohomology

set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K]

variable {K} {C : ∀ (L : Type) [Field L], Prop}

theorem cechAcyclicFor_Gm (hC : NormClass C) (hK : C K) :
    Cech.CechAcyclicFor (cartanData K) (Gm (SpecK K)) := by
  intro U _ 𝒰 h𝒰
  obtain ⟨L, L', _, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩ := h𝒰
  obtain rfl := eq_of_heq h
  exact cechAcyclic_Gm K L L' hC (hC.ext K L hK)

end WeilConjectures.Etale.GaloisCech


