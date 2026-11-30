-- Prove2me | Definitions.hex_44.hex_e7.Def_RPLib_FX_EtLpsi_002
-- name    : RPLib_FX_EtLpsi_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T02:11:22.795135+00:00
-- url     : https://prove2.me/theorems/44e79094-a26a-4e29-b508-804922159b87
-- title:
--   Étale Artin–Schreier sheaves L_ψ and their geometric stalks, library file 002
-- statement:
--   File 002 of the library for the étale Artin–Schreier sheaves $\mathcal{L}_\psi$ and their geometric stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
--   * `S4.Def_RP_EtLpsi_StalkL`: S4-EtLpsi, part 6: stalks of pulled-back Artin-Schreier sheaves through a lift
--
--   **Formalization note.** One file of a library formalizing the étale Artin–Schreier sheaf $\mathcal{L}_\psi$ on $\mathbb{A}^1_{\mathbb{F}_q}$, for $\psi$ an additive character of $\mathbb{F}_q$ with values in a commutative ring $\Lambda$: the sheaf of sections of the constant sheaf $\Lambda$ on the Artin–Schreier covering $y \mapsto y^q - y$ that transform by $\psi$ under the deck transformations, and the geometric stalks of its pullbacks $g^*\mathcal{L}_\psi$, which are free of rank one with the automorphisms of the geometric point acting through $\psi$. It builds on the published étale-sheaf library files (`RPLib_FX_EtPBC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in SGA 4 1/2, Lecture Notes in Math. 569, Springer (1977), §1 (the Lang torsor and the Artin-Schreier sheaves L_ψ); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116, Princeton (1988), Chapter 4

import Mathlib
import Definitions.hex_10.hex_39.Def_RPLib_FX_EtLpsi_001

/-!
# Étale Artin-Schreier sheaves L_ψ and their geometric stalks, library file 002

Declarations of the formalization of the étale Artin-Schreier sheaf L_ψ on A^1 over a finite field
F_q (ψ an additive character with values in a commutative ring Λ) and of the geometric stalks of its
pullbacks g^*L_ψ (free of rank one, Galois action through ψ), re-hosted declaration by declaration
from the library modules below, on top of the published étale-sheaf library files RPLib_FX_EtPBC_*.
Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
* `S4.Def_RP_EtLpsi_StalkL`: S4-EtLpsi, part 6: stalks of pulled-back Artin-Schreier sheaves through a lift
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLpsi_Lift =====
section

/-!
# S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover

For a field `Ω`, a point `t : Spec Ω ⟶ A^1_{F_q} = Spec (F_q[y]^{F_q})` (ring map **`ptHom t`**, with value `a` at
`y^q - y`) and a root `y ∈ Ω` of `y^q - y = a`, **`liftAt t y : Spec Ω ⟶ Spec F_q[y]`** (`y ↦ y`) lies over `t`
(**`liftAt_pr`**). The coordinate of any lift `l` is **`yOf l`** (a root, `yOf_root`). For an automorphism `τ` of
`Spec Ω` over `t` (ring map `σ`), the deck transformation of `liftAt t y` is `c` iff `σ y = y + c`
(**`actOfL_liftAt_iff`**); hence the deck transformations of lifts at `y₀`, `y₁`, `y₀ + y₁` add
(**`actOfL_liftAt_add`**).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω]

/-- **The deck transformation of `liftAt t y` under `τ` is `c` iff `σ y = y + c`.** -/
theorem actOfL_liftAt_iff (s : GeomPt (SX (asBase Fq))) {y : s.Ω}
    (hy : y ^ Fintype.card Fq - y = ptHom Fq s.pt (asPA Fq))
    (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) (c : (asCover Fq).G) :
    actOfL s (liftAt Fq s.pt y) (liftAt_pr Fq hy) τ hτ = c ↔
      autHom τ y = y + ptι Fq s.pt (deckVal Fq c) := by
  rw [actOfL_eq_iff]
  have e1 : τ ≫ liftAt Fq s.pt y = Spec.map (CommRingCat.ofHom ((autHom τ).comp (liftHom Fq s.pt y))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, autHom, CommRingCat.ofHom_hom, Spec.map_preimage, liftAt]
  have e2 : liftAt Fq s.pt y ≫ act (asCover Fq) c =
      Spec.map (CommRingCat.ofHom ((liftHom Fq s.pt y).comp (rh (asCover Fq) c))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, liftAt, act]
  rw [e1, e2]
  constructor
  · intro h
    have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    have h2 := RingHom.congr_fun h' (X : Fq[X])
    change autHom τ (eval₂ (ptι Fq s.pt) y X) =
      eval₂ (ptι Fq s.pt) y ((X : Fq[X]).comp (X + C (deckVal Fq c))) at h2
    rwa [eval₂_X, X_comp, eval₂_add, eval₂_X, eval₂_C] at h2
  · intro h
    congr 2
    refine Polynomial.ringHom_ext (R := Fq) (fun a => ?_) ?_
    · change autHom τ (eval₂ (ptι Fq s.pt) y (C a)) =
        eval₂ (ptι Fq s.pt) y ((C a).comp (X + C (deckVal Fq c)))
      rw [eval₂_C, C_comp, eval₂_C]
      exact autHom_ptHom Fq hτ _
    · change autHom τ (eval₂ (ptι Fq s.pt) y X) =
        eval₂ (ptι Fq s.pt) y ((X : Fq[X]).comp (X + C (deckVal Fq c)))
      rw [eval₂_X, X_comp, eval₂_add, eval₂_X, eval₂_C]
      exact h

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_StalkL =====
section

/-!
# S4-EtLpsi, part 6: stalks of pulled-back Artin-Schreier sheaves through a lift

For `g : Z ⟶ A^1_{F_q}`, a geometric point `s` of `Z` and a lift `l` of `s ≫ g` to the Artin-Schreier cover,
**`stalkL g s l hl : (g^* L_ψ)_s ≅ Λ`** (`pullStalkIso`, then `stalkFVAt`). An automorphism `τ` of `Spec Ω` over `Z`
acts on it by `ψ(-c)`, `c` the deck transformation of `l` under `τ` (**`stalkL_stalkAut`**, inverse form
`stalkAut_stalkL_inv`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **The stalk of `g^* L_ψ` at `s` through a lift `l` of `s ≫ g`.** -/
def stalkL {Z : Scheme.{0}} (g : Z ⟶ SX (asBase Fq)) (s : GeomPt Z)
    (l : Spec (CommRingCat.of s.Ω) ⟶ SY (asCover Fq)) (hl : l ≫ pr (asCover Fq) = (s.map g).pt) :
    (s.stalkF Λ).obj ((pull g Λ).obj (Lu Fq Λ ψ)) ≅ ModuleCat.of Λ Λ :=
  (pullStalkIso g Λ s).app (Lu Fq Λ ψ) ≪≫ stalkFVAt Λ (asRep Fq Λ ψ) (s.map g) l hl

/-- **`τ` acts on `(g^* L_ψ)_s ≅ Λ` by `ψ(-c)`.** -/
theorem stalkL_stalkAut {Z : Scheme.{0}} (g : Z ⟶ SX (asBase Fq)) (s : GeomPt Z)
    (l : Spec (CommRingCat.of s.Ω) ⟶ SY (asCover Fq)) (hl : l ≫ pr (asCover Fq) = (s.map g).pt)
    {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)} (hτ : τ ≫ s.pt = s.pt)
    (x : (s.stalkF Λ).obj ((pull g Λ).obj (Lu Fq Λ ψ))) :
    (stalkL Fq Λ ψ g s l hl).hom.hom (((s.stalkAut Λ τ hτ).app ((pull g Λ).obj (Lu Fq Λ ψ))).hom x) =
      ψ (-deckVal Fq (actOfL (s.map g) l hl τ (map_aut g s hτ))) * (stalkL Fq Λ ψ g s l hl).hom.hom x := by
  have h1 := stalkAut_pullStalkIso_apply g s hτ (Lu Fq Λ ψ) x
  have h2 := stalkAut_stalkFVAt Λ (asRep Fq Λ ψ) (s.map g) l hl τ (map_aut g s hτ)
    ((stalkFVAt Λ (asRep Fq Λ ψ) (s.map g) l hl).hom.hom (((pullStalkIso g Λ s).hom.app (Lu Fq Λ ψ)).hom x))
  erw [iso_hom_inv_apply] at h2
  change (stalkFVAt Λ (asRep Fq Λ ψ) (s.map g) l hl).hom.hom (((pullStalkIso g Λ s).hom.app (Lu Fq Λ ψ)).hom
      (((s.stalkAut Λ τ hτ).app ((pull g Λ).obj (Lu Fq Λ ψ))).hom x)) =
    _ * (stalkFVAt Λ (asRep Fq Λ ψ) (s.map g) l hl).hom.hom (((pullStalkIso g Λ s).hom.app (Lu Fq Λ ψ)).hom x)
  rw [h1]
  erw [h2]
  rw [iso_inv_hom_apply]
  rfl

end RamanujanPetersson.EtLpsi

end

end


