-- Prove2me | Definitions.hex_ae.hex_08.Def_RPLib_FX_EtPD2A_004
-- name    : RPLib_FX_EtPD2A_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:37:57.738093+00:00
-- url     : https://prove2.me/theorems/ae0809dc-f324-5d97-b573-3c91e73fd830
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 004
-- statement:
--   File 004 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
--   * `S4.Def_RP_EtPBC_C2_FibP1`: S4-EtPBC-C2, part 6b: fibres that are opens of `P¹_K` land in `CurveHn.P1.cptOf` (FIB-TR)
--   * `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
--   * `S4.Def_RP_EtPD2_A_FibVan`: S4-EtPD2-A (T'), part 1: higher cohomology of `i_* j_! G` vanishes when `G` is zero on a nonempty open
--   * `S4.Def_RP_EtPD2_A_FibExc`: S4-EtPD2-A (T'), part 4a: excision on the fibre of `A^1_S` at a `K`-rational point with `U_s` nonempty
--   * `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
--   * `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
--   * `S4.Def_RP_EtPD2_A_TrAbsG`: S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_7a.hex_d1.Def_RPLib_FX_EtArithA_002
import Definitions.hex_d4.hex_f0.Def_RPLib_FX_EtPD2A_001
import Definitions.hex_a1.hex_21.Def_RPLib_FX_EtPD2A_002

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 004

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
* `S4.Def_RP_EtPBC_C2_FibP1`: S4-EtPBC-C2, part 6b: fibres that are opens of `P¹_K` land in `CurveHn.P1.cptOf` (FIB-TR)
* `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
* `S4.Def_RP_EtPD2_A_FibVan`: S4-EtPD2-A (T'), part 1: higher cohomology of `i_* j_! G` vanishes when `G` is zero on a nonempty open
* `S4.Def_RP_EtPD2_A_FibExc`: S4-EtPD2-A (T'), part 4a: excision on the fibre of `A^1_S` at a `K`-rational point with `U_s` nonempty
* `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
* `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
* `S4.Def_RP_EtPD2_A_TrAbsG`: S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- `geomPtAt t ≫ i ≅ geomPtAt (i t)` when `i` induces an isomorphism of residue fields at `t`. -/
def mapPtIso' (t : Z) [IsIso (i.residueFieldMap t)] : ((geomPtAt t).map i).point ≅ (geomPtAt (i t)).point :=
  GPtIso.ptIso (GPtIso.overIsoGeomPtAt (i t) ((geomPtAt t).map i) _ (pt_map' i t) (sep_map' i t))

variable [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]

/-- **`(i_* G)_(i t) = 0` when `G_t = 0`** (`i` a closed immersion). -/
theorem isZero_push_closed (G : EtSh Λ Z) (t : Z) (h : IsZero (stalk Λ G t)) :
    IsZero (stalk Λ ((push i Λ).obj G) (i t)) := by
  have := isIso_residueFieldMap i t
  exact (h.of_iso ((pushStalkIso Λ i (geomPtAt t)).app G)).of_iso ((ptIsoSheafFiber Λ (mapPtIso' i t)).app _)

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.CurveHn


end

-- ===== S4.Def_RP_EtPBC_C1_RcEx =====
section

/-!
# S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)

For a short exact `0 ⟶ F' ⟶ F ⟶ F'' ⟶ 0` of etale sheaves on `X` and `c : Cpt f`, `f : X ⟶ B`:

* **`rshriek_stalk_exact`**: at a geometric point `s` with `PBCGood Λ c.fbar s`, the stalk sequence
  `(R^q f_! F')_s ⟶ (R^q f_! F)_s ⟶ (R^q f_! F'')_s` is exact (from `pbcEquivC_natural` and the
  covariant `Ext` sequence of the fibre);
* **`exact_of_closed`, `mono_of_closed`, `epi_of_closed`**: on a scheme locally of finite type over a field,
  exactness, monos and epis of etale sheaves are detected at closed points (from `isZero_of_closed`);
* **`rshriek_exact`**: if `f` is `PBCGood` at the closed points of `B` (`B` locally of finite type over `K`),
  `R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` is exact; **`rshriek_mono`**: its left map is a mono when
  `R^p f_! F'' = 0` (`q = p + 1`), and always for `q = 0` (**`rshriek_mono_zero`**); **`rshriek_epi`**: its right map
  is an epi when `R^(q+1) f_! F' = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

section Transport

end Transport

section ExtGen

open Abelian

/- Kernel cost (laptop): each declaration whose statement mentions `H Λ F n`/`Hmap` costs ~2.5 s (the H/Ext
crossing of kb/lean_kernel_syntactic_hypothesis_match.md); so `hmap_exact₂` is inlined in `rshriek_stalk_exact`. -/

end ExtGen

section HGen

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} {A₁ A₂ A₃ : EtSh Λ Y} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
  (w : a ≫ b = 0)

/-- `H^(p+1)(A₁) ⟶ H^(p+1)(A₂)` is injective when `H^p(A₃) = 0`. -/
theorem hmap_injective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : H Λ A₃ p, z = 0) : Function.Injective (Hmap Λ a (p + 1)) :=
  fun x x' h => ext_injective a b w _ hS p h0 x x' h

end HGen

section Closed

open ZeroObject

end Closed

section RC

end RC

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C2_FibP1 =====
section

/-! # S4-EtPBC-C2, part 6b: fibres that are opens of `P¹_K` land in `CurveHn.P1.cptOf` (FIB-TR)

* `fibJ c s eP`, `fibP1Iso c s eP eB hf`: if `c.i` is an isomorphism and the fibre `P_s` of the ambient is
  `eP : P_s ≅ P¹_K` over `eB : Spec Ω ≅ Spec K`, then `fibCpt c s` is isomorphic, as compactification data, to
  `CurveHn.P1.cptOf (fibJ c s eP)` (`fibJ = j_s ≫ i_s ≫ eP`, an open immersion);
* `P1.cptOver gS jS`: the compactification `U ⊆ P¹_S → S` of an open `jS : U ⟶ P¹_S` (`Z = P = P¹_S`, `i = 𝟙`);
  `fibOverP1 gS s : P¹_S` fibre `≅ P¹_K` and **`P1.fibOverIso gS jS s`**:
  `CptIso (fibCpt (P1.cptOver gS jS) s) (CurveHn.P1.cptOf (fibJ ..))` at a `K`-rational `s`.
With `hcTr` (C2_HcTr), `h1cEquiv` and the `P1.cptOf` results apply to the fibres.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.CurveHn

section Gen

end Gen

section Over
variable {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

variable (s : GeomPt S)

variable [IsIso (s.pt ≫ gS)]

/-- The fibre of `P¹_S` at a `K`-rational point is `P¹_K`. -/
def fibOverP1 : fib (pullback.snd (P1.toSpecK K) gS) s ≅ P1 K :=
  asIso (fibι (pullback.snd (P1.toSpecK K) gS) s ≫ pullback.fst (P1.toSpecK K) gS)

end Over

end RamanujanPetersson.EtPBC.C2


end

-- ===== S4.Def_RP_EtPD2_A_OpCpt =====
section

/-!
# S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀`, `openCpt c₀ ι : Cpt (ι ≫ f₀)` keeps `P`, `Z`, `i`, `fbar`
and uses `ι ≫ c₀.j`. The counit `ι_! ι^* ⟶ 𝟭` gives the natural map (extension by zero)
`extForget : ι^* ⋙ ext_U ⟶ ext` and `rForget q : ι^* ⋙ R^q (ι ≫ f₀)_! ⟶ R^q f₀_!`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι]

variable (Λ : Type u) [CommRing Λ]

/-- **Extension by zero along `ι`**: `i_* (ι ≫ j)_! ι^* F ≅ i_* j_! ι_! ι^* F ⟶ i_* j_! F`, natural in `F`. -/
def extForget : pull ι Λ ⋙ (openCpt c₀ ι).ext Λ ⟶ c₀.ext Λ where
  app F := (push c₀.i Λ).map ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F) ≫
    (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F))
  naturality F F' φ := by
    have h : (lsh (ι ≫ c₀.j) Λ).map ((pull ι Λ).map φ) ≫ ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F') ≫
        (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F')) =
        ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F) ≫ (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F)) ≫
          (lsh c₀.j Λ).map φ := by
      rw [← Category.assoc, (lshCompIso ι c₀.j).hom.naturality, Category.assoc, Category.assoc,
        Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
      congr 2
      exact (lshPullAdj ι Λ).counit.naturality φ
    show (push c₀.i Λ).map ((lsh (ι ≫ c₀.j) Λ).map ((pull ι Λ).map φ)) ≫ _ =
      _ ≫ (push c₀.i Λ).map ((lsh c₀.j Λ).map φ)
    rw [← Functor.map_comp, ← Functor.map_comp, h]

theorem extForget_app (F : EtSh Λ X₀) : (extForget c₀ ι Λ).app F =
    (push c₀.i Λ).map ((lshCompIso ι c₀.j).hom.app ((pull ι Λ).obj F) ≫
      (lsh c₀.j Λ).map ((lshPullAdj ι Λ).counit.app F)) := rfl

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_FibVan =====
section

/-!
# S4-EtPD2-A (T'), part 1: higher cohomology of `i_* j_! G` vanishes when `G` is zero on a nonempty open

For a compactification `c` whose ambient embeds into `P¹_k` by a closed immersion `ι` and a sheaf `G` on `X` whose
stalks vanish on a nonempty open `T ⊆ X`: the point of `X` over the generic point of `P¹` (if any) lies in `T`
(it specializes to every point of `X`), so the generic stalk of `ι_* i_* j_! G` vanishes (`genStalk_ext`) and
`H^(n+1)(c.P, i_* j_! G) = 0` (`H_ext_succ_eq_zero`, from `P1.H_closed`). This is the excision input of (T').
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- The generic stalk of `ι_* i_* j_! G` vanishes when `G` vanishes at every point over the generic point. -/
theorem genStalk_ext {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (ι : c.P ⟶ P1 k) [IsClosedImmersion ι]
    (G : EtSh Λ X) (hG : ∀ x : X, ι (c.i (c.j x)) = P1.genPt k → IsZero (stalk Λ G x)) :
    IsZero (Cech.Mx ((push ι Λ).obj ((c.ext Λ).obj G)) (P1.genPt k)) := by
  by_cases h1 : P1.genPt k ∈ Set.range ι
  · obtain ⟨z, hz⟩ := h1
    rw [← hz]
    refine StkTr.isZero_push_closed ι Λ _ z ?_
    by_cases h2 : z ∈ Set.range c.i
    · obtain ⟨w, rfl⟩ := h2
      refine StkTr.isZero_push_closed c.i Λ _ w ?_
      by_cases h3 : w ∈ Set.range c.j
      · obtain ⟨x, rfl⟩ := h3
        exact StkTr.isZero_lsh c.j _ x (hG x hz)
      · exact lsh_stalk_isZero c.j Λ (geomPtAt w) (by rwa [center_geomPtAt]) _
    · exact push_stalk_isZero_of_not_mem Λ c.i (geomPtAt z) (by rwa [center_geomPtAt]) _
  · exact push_stalk_isZero_of_not_mem Λ ι (geomPtAt (P1.genPt k)) (by rwa [center_geomPtAt]) _

/-- **`H^(n+1)(c.P, i_* j_! G) = 0`** when `G` vanishes on a nonempty open of `X` (ambient closed in `P¹`). -/
theorem H_ext_succ_eq_zero {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (ι : c.P ⟶ P1 k) [IsClosedImmersion ι]
    (G : EtSh Λ X) {T : Set X} (hT : IsOpen T) (hTne : T.Nonempty) (hG : ∀ x ∈ T, IsZero (stalk Λ G x))
    (n : ℕ) (e : H Λ ((c.ext Λ).obj G) (n + 1)) : e = 0 :=
  (closedH Λ ι _ (n + 1)).symm.injective (by
    rw [map_zero]
    exact P1.H_closed k _ (genStalk_ext k c ι G fun x hx => hG x (mem_of_genPt k c ι hT hTne x hx)) n _)

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_FibExc =====
section

/-!
# S4-EtPD2-A (T'), part 4a: excision on the fibre of `A^1_S` at a `K`-rational point with `U_s` nonempty

For `U ⊆ A^1_S` open and a `K`-rational geometric point `s` of `S` (`s.pt ≫ gS` an isomorphism) whose fibre `U_s`
is nonempty: the fibre of `A^1_S` meets `U` in a nonempty open (`nonempty_fibMeet`), so the fibre of the closed part
`F_Z` vanishes there and has `H^(n+1) = 0` on `P¹_K` (`H_fibQuot_eq_zero`, excision of the finitely many points of
`A^1_s \ U_s`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

section Gen

variable {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (s : GeomPt B)

theorem fibOpenMap_ι : fibOpenMap c₀ ι s ≫ cptιX c₀ s = cptιX (openCpt c₀ ι) s ≫ ι :=
  pullback.lift_fst _ _ _

/-- It is nonempty when `U_s` is. -/
theorem nonempty_fibMeet [Nonempty (cptXs (openCpt c₀ ι) s)] : ((cptιX c₀ s) ⁻¹' Set.range ι).Nonempty := by
  obtain ⟨u⟩ := ‹Nonempty (cptXs (openCpt c₀ ι) s)›
  refine ⟨fibOpenMap c₀ ι s u, cptιX (openCpt c₀ ι) s u, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← fibOpenMap_ι, Scheme.Hom.comp_apply]

end Gen

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]
  (s : GeomPt S) [IsIso (s.pt ≫ gS)] [Nonempty (cptXs (openCpt (A1.cptOver K gS) ι) s)]

/-- **Excision on the fibre**: `H^(n+1)` of the fibre of `F_Z` vanishes (`P¹_K`, `U_s ≠ ∅`). -/
theorem H_fibQuot_eq_zero (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (n : ℕ)
    (z : H Λ (((fibCpt (A1.cptOver K gS) s).ext Λ).obj
      ((pull (cptιX (A1.cptOver K gS) s) Λ).obj (quotCut Λ ι.opensRange F))) (n + 1)) : z = 0 :=
  haveI : IsClosedImmersion (show (fibCpt (A1.cptOver K gS) s).P ⟶ P1 K from (fibOverP1 gS s).hom) :=
    (inferInstance : IsClosedImmersion (fibOverP1 gS s).hom)
  H_ext_succ_eq_zero K (fibCpt (A1.cptOver K gS) s)
    (show (fibCpt (A1.cptOver K gS) s).P ⟶ P1 K from (fibOverP1 gS s).hom) _
    (isOpen_fibMeet (A1.cptOver K gS) ι s) (nonempty_fibMeet (A1.cptOver K gS) ι s)
    (fun x hx => isZero_stalk_fibQuot (A1.cptOver K gS) ι s F x hx) n z

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_FrgIso =====
section

/-!
# S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀` with image `W`, `extForget` factors as the isomorphism
`extOpenIso : i_* (ι ≫ j)_! ι^* F ≅ i_* j_! F_W` followed by `i_* j_!(F_W ⟶ F)` (`extForget_app_eq`), so
`rForget q = R^q fbar_*(extOpenIso) ≫ R^q f₀_!(F_W ⟶ F)` (`rForget_app_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (Λ : Type u)
  [CommRing Λ]

/-- **Extension by zero = `extOpenIso` then `i_* j_!(F_W ⟶ F)`.** -/
theorem extForget_app_eq (F : EtSh Λ X₀) : (extForget c₀ ι Λ).app F =
    (extOpenIso c₀ ι Λ F).hom ≫ (c₀.ext Λ).map (openCutι Λ ι.opensRange F) := by
  rw [extForget_app, lshPullAdj_counit_app, ← lshToOpenCut_comp]
  simp only [extOpenIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, asIso_hom, Functor.comp_map,
    Functor.map_comp, Category.assoc]

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_TrAbsA =====
section

/-!
# S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`

`HmapF`, `HisoF`, `stk`, `pbcF` are `Hmap`, `Hiso`, the stalk map at `s` and S4-EtPBC-C1's `pbcEquiv` as plain
functions; statements about them keep the additive-structure instances on `H Λ F n` (whose `Ext` instance terms the
kernel re-checks per declaration) out of later declarations. Naturality, composition and bijectivity lemmas.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

variable {Λ : Type} [CommRing Λ] {B : Scheme.{0}} (s : GeomPt B)

theorem HmapF_HmapF {X : Scheme.{0}} {A A' A'' : EtSh Λ X} (f : A ⟶ A') (g : A' ⟶ A'') (n : ℕ) (x : H Λ A n) :
    HmapF g n (HmapF f n x) = HmapF (f ≫ g) n x :=
  Hmap_Hmap Λ f g n x

theorem HisoF_HmapF {X : Scheme.{0}} {G G' K K' : EtSh Λ X} (a : G ⟶ K) (b : G' ⟶ K') (e : G ≅ G') (e' : K ≅ K')
    (w : a ≫ e'.hom = e.hom ≫ b) (n : ℕ) (x : H Λ G n) : HisoF e' n (HmapF a n x) = HmapF b n (HisoF e n x) :=
  hiso_hmap a b e e' w n x

theorem stk_comp3 {M N L L' : EtSh Λ B} (φ : M ⟶ N) (ψ : N ⟶ L) (χ : L ⟶ L') (y : (s.stalkF Λ).obj M) :
    stk s (φ ≫ ψ ≫ χ) y = stk s χ (stk s (φ ≫ ψ) y) := by
  rw [← Category.assoc]
  exact stk_comp s (φ ≫ ψ) χ y

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_TrAbsG =====
section

/-!
# S4-EtPD2-A (T'), part 5c: the stalk of `R^q f_!(α) ≫ rForget q` on fibres

`pbcHcF` is bijective; `pbcHcEquiv` is the equivalence `(R^q f_! F)_s ≃ H^q_c(X_s, F|X_s)`, `pbcHcSymmF` its inverse.

Generic (any `c₀`, open `ι : U ⟶ X₀`, `α : G ⟶ ι^* F`, `PBCGood` point `s`): `fibForgetC F` is the fibre at `s` of
`extForget` (`extFib`); `fibForget α` is the map of `H_c`-defining sheaves on the fibre `P_s` (`cutUnivIso`);
**`pbcHcF_rForget`**: through `pbcHcF`, the stalk of `R^q f_!(α) ≫ rForget q` at `s` is `H^q(fibForget α)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

section Shriek

end Shriek

section Gen

variable {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (s : GeomPt B)
  {Λ : Type} [CommRing Λ]

/-- **The fibre of `extForget` at `F`** on `P_s` (through `extFib`). -/
def fibForgetC (F : EtSh Λ X₀) :
    ((fibCpt (openCpt c₀ ι) s).ext Λ).obj ((pull (cptιX (openCpt c₀ ι) s) Λ).obj ((pull ι Λ).obj F)) ⟶
      ((fibCpt c₀ s).ext Λ).obj ((pull (cptιX c₀ s) Λ).obj F) :=
  (extFib (openCpt c₀ ι) s ((pull ι Λ).obj F)).inv ≫ (pull (fibι c₀.fbar s) Λ).map ((extForget c₀ ι Λ).app F) ≫
    (extFib c₀ s F).hom

/-- **The fibre forget map** on `P_s`: the fibre of `i_*(ι ≫ j)_!(α)` followed by `fibForgetC`, between the sheaves
whose `H^q` are `H^q_c(U_s, G)` and `H^q_c(X₀_s, F)`. -/
def fibForget {G : EtSh Λ U} {F : EtSh Λ X₀} (α : G ⟶ (pull ι Λ).obj F) :
    ((fibCpt (openCpt c₀ ι) s).ext Λ).obj (cut Λ Set.univ ((pull (cptιX (openCpt c₀ ι) s) Λ).obj G)) ⟶
      ((fibCpt c₀ s).ext Λ).obj (cut Λ Set.univ ((pull (cptιX c₀ s) Λ).obj F)) :=
  (((fibCpt (openCpt c₀ ι) s).ext Λ).mapIso (cutUnivIso ((pull (cptιX (openCpt c₀ ι) s) Λ).obj G)).symm).inv ≫
    ((((fibCpt (openCpt c₀ ι) s).ext Λ).map ((pull (cptιX (openCpt c₀ ι) s) Λ).map α) ≫ fibForgetC c₀ ι s F) ≫
      (((fibCpt c₀ s).ext Λ).mapIso (cutUnivIso ((pull (cptιX c₀ s) Λ).obj F)).symm).hom)

end Gen

end RamanujanPetersson.EtPD2A


end


