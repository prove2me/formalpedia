-- Prove2me | Definitions.hex_7f.hex_85.Def_WeilConjectures_Etale_TorsorRingSimplyTransitiveDefs
-- name    : WeilConjectures_Etale_TorsorRingSimplyTransitiveDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:03:02.805609+00:00
-- url     : https://prove2.me/theorems/7f85be72-a34e-5a29-bd03-d5425be674fa
-- title:
--   The ring of a finite étale torsor over an affine scheme
-- statement:
--   Let $S$ be a ring, $M$ an abelian group and $P$ a finite étale $M$-torsor over $\operatorname{Spec}S$ (Lean `FEtTorsor`), with ring of global sections $D=\Gamma(P,\mathcal O)$, an $S$-algebra. The file introduces:
--
--   - `torsorRingAut P m`: the $S$-algebra automorphism of $D$ induced by the action of $m\in M$;
--   - `torsorPoint P φ`: for $P$ affine and a ring map $\varphi:D\to\Omega$, the morphism $\operatorname{Spec}\Omega\to P$ it defines.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ), p. 4. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Section 7, discussion of Galois covers (tag 03SF), p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra
import Definitions.hex_40.hex_42.Def_WeilConjectures_P1Proper_Torsor0A5GBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The ring of a finite étale torsor over an affine scheme -/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

variable {S : Type} [CommRing S] {M : Type*} [AddCommGroup M]

/-- The `S`-algebra automorphism of `Γ(P, ⊤)` given by the action of `m`. -/
def torsorRingAut (P : FEtTorsor (Spec (.of S)) M) (m : M) :
    letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
    Γ(P.E, ⊤) ≃ₐ[S] Γ(P.E, ⊤) :=
  letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
  { toFun := (P.act m).appTop.hom
    invFun := (P.act (-m)).appTop.hom
    left_inv := fun x ↦ by
      change ((P.act m).appTop ≫ (P.act (-m)).appTop).hom x = x
      rw [← Scheme.Hom.comp_appTop, ← P.act_add, neg_add_cancel, P.act_zero]
      rfl
    right_inv := fun x ↦ by
      change ((P.act (-m)).appTop ≫ (P.act m).appTop).hom x = x
      rw [← Scheme.Hom.comp_appTop, ← P.act_add, add_neg_cancel, P.act_zero]
      rfl
    map_mul' := map_mul _
    map_add' := map_add _
    commutes' := fun s ↦ by
      change ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ P.p.appTop ≫ (P.act m).appTop).hom s =
        ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ P.p.appTop).hom s
      rw [← Scheme.Hom.comp_appTop, P.act_p] }

/-- The point `Spec Ω → P.E` defined by a ring map `Γ(P, ⊤) → Ω`. -/
def torsorPoint (P : FEtTorsor (Spec (.of S)) M) [IsAffine P.E] {Ω : Type} [CommRing Ω]
    (φ : Γ(P.E, ⊤) →+* Ω) : Spec (.of Ω) ⟶ P.E :=
  Spec.map (CommRingCat.ofHom φ) ≫ P.E.isoSpec.inv

end WeilConjectures.Etale


