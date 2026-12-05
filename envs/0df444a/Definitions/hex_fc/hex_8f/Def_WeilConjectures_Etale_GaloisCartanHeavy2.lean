-- Prove2me | Definitions.hex_fc.hex_8f.Def_WeilConjectures_Etale_GaloisCartanHeavy2
-- name    : WeilConjectures_Etale_GaloisCartanHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:07.403955+00:00
-- url     : https://prove2.me/theorems/fc8f5f85-11bd-5bcb-b66a-a92824a5e4ad
-- title:
--   Vanishing of $\operatorname{Ext}^{p+1}(\mathbb Z[\operatorname{Spec}L],\mathbb G_m)$ for norm-surjective fields
-- statement:
--   With $C$ a `NormClass` and $K\in C$: for every finite separable extension $L/K$ and $p\ge 0$, $\operatorname{Ext}^{p+1}(\mathbb Z[\operatorname{Spec}L],\mathbb G_m)=0$ on $(\operatorname{Spec}K)_{ét}$ (`ext_Gm_subsingleton`), i.e. $H^{p+1}(L,\mathbb G_m)=0$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 10.9 (tag 03F9): vanishing of higher Čech cohomology on a cofinal system of coverings implies vanishing of cohomology, p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8f.hex_88.Def_WeilConjectures_Etale_CechInjectiveAcyclicHeavy
import Definitions.hex_e0.hex_b2.Def_WeilConjectures_Etale_GaloisCartanHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of $\operatorname{Ext}^{p+1}(\mathbb Z[\operatorname{Spec}L],\mathbb G_m)$ for norm-surjective fields -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian

namespace WeilConjectures.Etale.GaloisCech

open WeilConjectures.GaloisCohomology

set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K]

variable {K} {C : ∀ (L : Type) [Field L], Prop}

theorem ext_Gm_subsingleton (hC : NormClass C) (hK : C K) (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (p : ℕ) :
    Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology (SpecK K)) (etaleObj K L))
      (Gm (SpecK K)) (p + 1)) :=
  Cech.cartan (cartanData K) (cechAcyclicFor_Gm hC hK)
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, rfl⟩ p

end WeilConjectures.Etale.GaloisCech


