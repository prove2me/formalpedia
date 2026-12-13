-- Prove2me | Definitions.hex_9a.hex_a5.Def_RPLib_FX_EtCupA_022
-- name    : RPLib_FX_EtCupA_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:34:41.086171+00:00
-- url     : https://prove2.me/theorems/9aa5b225-37c1-56f4-aa0e-6f147eccc3c0
-- title:
--   The relative cup pairing of an open curve over a base, library file 022
-- statement:
--   File 022 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_Diag`: S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)
--   * `S4.Def_RP_EtCupA_Pair`: S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form
--   * `S4.Def_RP_EtCupA_DAmb`: S4-EtCup-A, STALK (D, generic): the closed change of ambient and its base change
--   * `S4.Def_RP_EtCupA_Gen`: S4-EtCup-A, part 8 (STALK): the cup pairing of a general pairing
--   * `S4.Def_RP_EtCupA_Abs`: S4-EtCup-A, part 5: the absolute cup pairing on `A^1_K` (the same recipe over `Spec K`)
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_e9.hex_27.Def_RPLib_FX_EtArithA_007
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_7f.hex_15.Def_RPLib_FX_EtCupA_005
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006

/-!
# The relative cup pairing of an open curve over a base, library file 022

Declarations of the formalization of the cup product pairing
R^1 f_! F tensor R^1 f_! (F^dual) -> Lambda(-1) for f : U -> S, U open in A^1 x S (cupRel: Kuenneth
isomorphism, restriction to the diagonal, evaluation, trace), of its adjoint map (a4map), of the absolute
pairing on the affine line (cupAbs) and of the compatibility of all the pieces with base change to a
rational point of S (cupRel_stalk_lisse),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth and Frobenius structure libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_Degen_* and
RPLib_FX_FourB_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupA_Diag`: S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)
* `S4.Def_RP_EtCupA_Pair`: S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form
* `S4.Def_RP_EtCupA_DAmb`: S4-EtCup-A, STALK (D, generic): the closed change of ambient and its base change
* `S4.Def_RP_EtCupA_Gen`: S4-EtCup-A, part 8 (STALK): the cup pairing of a general pairing
* `S4.Def_RP_EtCupA_Abs`: S4-EtCup-A, part 5: the absolute cup pairing on `A^1_K` (the same recipe over `Spec K`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_Diag =====
section

/-!
# S4-EtCup-A, part 2: restriction to the relative diagonal (DIAG)

For `c : Cpt f` and `cc := c.prod c`, `cD c := c.pushAlong (dP c) cc.fbar (dP_fbar c) : Cpt f` is `c` with its
ambient pushed into `cc.P` along the diagonal `dP`. Then
* `diagP c E : cc.ext E ⟶ (cD c).ext (Δ^* E)` is `cc.i_*` of the unit `cc.j_!E ⟶ dZ_* dZ^* cc.j_!E`, followed by
  the base change `dZ^* cc.j_! E ≅ c.j_! Δ^* E` of the pullback square `isPullback_dX` and `dZ ≫ cc.i = c.i ≫ dP`;
* `ambIso c ι fbar' h q F : R^q (c.pushAlong ι fbar' h)_! F ≅ R^q c_! F` (independence of a closed change of
  ambient, as `Cpt.rshriekPushAlongIso`, but built from the derived closed core `EtArithA.core2` with `i = 𝟙 B`
  and `pushId`, whose base change is `core2_sigma_hom` + `bcCell_id`);
* **`diagRes c q E : R^q (f ×_B f)_! E ⟶ R^q f_! (Δ^* E)`** is `R^q cc.fbar_*` of `diagP`, followed by
  `ambIso c (dP c)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-! Atomic instance terms: an instance argument applied to variables only is never abstracted into an
auxiliary `_proof_` constant by the definition elaborator, so the bodies below and later statements (with these
local instances) contain syntactically equal instance terms. -/

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

section Amb

end Amb

variable (Λ) in
/-- **Restriction to the relative diagonal**: `R^q (f ×_B f)_! E ⟶ R^q f_! (Δ^* E)`. -/
def diagRes (q : ℕ) (E : EtSh Λ (pullback f f)) :
    ((c.prod c).Rshriek Λ q).obj E ⟶ (c.Rshriek Λ q).obj ((pull (dg f) Λ).obj E) :=
  ((push (c.prod c).fbar Λ).rightDerived q).map (diagP Λ c E) ≫
    (ambIso Λ c (dP c) (c.prod c).fbar (dP_fbar c) q ((pull (dg f) Λ).obj E)).hom

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Pair =====
section

/-!
# S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form

* `diagTens F G : Δ^*(pr1^*F ⊗ pr2^*G) ⟶ F ⊗ G` (`pullTensMap` and `Δ ≫ pr_i = 𝟙`);
* `evD F : F^∨ ⊗ F ⟶ Λ` (evaluation, sheafified `EtLpsi.evPre`), `evU F : F ⊗ F^∨ ⟶ Λ` (after the symmetry);
* for a tower compactification `c` of `f : X ⟶ S` (`hc : C2.IsTower K gS c.fbar`):
  `ext11 = (kunnethIso … 1 … 1).inv : R^1 f_! F ⊗ R^1 f_! G ⟶ R^2 (f ×_S f)_!(F ⊠ G)` (`isIso_ext11`);
* **`cupG … tr F … : R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T`** `:= tr ∘ R^2 f_!(evU ∘ diagTens) ∘ diagRes ∘ ext11` for a
  trace `tr : R^2 f_! Λ ⟶ T`; **`a4G`** its adjoint `R^1 f_!(F^∨) ⟶ Hom(R^1 f_! F, T)` (`EtLpsi.curry`), `a4G_spec`.
Stated for a generic `c` (the kernel check of the `openCpt` instance directly took ~90 s; see part 4).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtLpsi

section Gen

end Gen

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar)

/-- **The cup pairing** `R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T` attached to a trace `tr : R^2 f_! Λ ⟶ T`. -/
def cupG {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (F : EtSh Λ X)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    (c.Rshriek Λ 1).obj F ⊗ (c.Rshriek Λ 1).obj (dualSh F) ⟶ T :=
  ext11 K Λ p l hl m hΛ gS c hc F (dualSh F) hF hM hD ≫ diagRes Λ c 2 (boxT Λ F (dualSh F)) ≫
    (c.Rshriek Λ 2).map (diagTens Λ F (dualSh F) ≫ evU F) ≫ tr

/-- **The adjoint map** `R^1 f_!(F^∨) ⟶ Hom(R^1 f_! F, T)` of `cupG`. -/
def a4G {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (F : EtSh Λ X)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    (c.Rshriek Λ 1).obj (dualSh F) ⟶ homSh ((c.Rshriek Λ 1).obj F) T :=
  curry ((tensSwap _ _).hom ≫ cupG K Λ p l hl m hΛ gS c hc tr F hF hM hD)

/-- `ev ∘ (a4G ⊗ 1) = cupG ∘ swap` at the presheaf level. -/
theorem a4G_spec {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (F : EtSh Λ X)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    (a4G K Λ p l hl m hΛ gS c hc tr F hF hM hD).hom ▷ ((c.Rshriek Λ 1).obj F).obj ≫
        evPre ((c.Rshriek Λ 1).obj F) T =
      tensPre Λ _ _ ≫ ((tensSwap _ _).hom ≫ cupG K Λ p l hl m hΛ gS c hc tr F hF hM hD).hom :=
  curry_ev _

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DAmb =====
section

/-!
# S4-EtCup-A, STALK (D, generic): the closed change of ambient and its base change

All schemes and maps are variables.
* `ambCore ι fbar' g h q Y : R^q fbar'_* (ι_* Y) ≅ R^q g_* Y` (`core2` with `i = 𝟙 B`, then `pushId`),
  `ambCore_natural`, and **`ambCore_bc`**: its base change square (`core2_sigma_hom` + `bcCell_id`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

section Amb

variable {P₀ P' B P₁ P₁' B₁ : Scheme.{u}}
  (ι : P₀ ⟶ P') [IsClosedImmersion ι] (fbar' : P' ⟶ B) (g : P₀ ⟶ B) (h : ι ≫ fbar' = g)

variable (ι₁ : P₁ ⟶ P₁') [IsClosedImmersion ι₁] (fbar₁' : P₁' ⟶ B₁) (g₁ : P₁ ⟶ B₁)
  (h₁ : ι₁ ≫ fbar₁' = g₁) (sP : P₁ ⟶ P₀) (sP' : P₁' ⟶ P') (gB : B₁ ⟶ B)
  (wι : ι₁ ≫ sP' = sP ≫ ι) (wf : fbar₁' ≫ gB = sP' ≫ fbar') (wg : g₁ ≫ gB = sP ≫ g)

/-- **Base change of the closed change of ambient.** -/
theorem ambCore_bc (q : ℕ) (Y : EtSh Λ P₀) :
    (pull gB Λ).map (ambCore Λ ι fbar' g h q Y).hom ≫ bcMorSq Λ sP gB g g₁ wg q Y =
      bcMorSq Λ sP' gB fbar' fbar₁' wf q ((push ι Λ).obj Y) ≫
        ((push fbar₁' Λ).rightDerived q).map ((bcCell Λ sP sP' ι ι₁ wι).app Y) ≫
        (ambCore Λ ι₁ fbar₁' g₁ h₁ q ((pull sP Λ).obj Y)).hom := by
  have wi : 𝟙 B₁ ≫ gB = gB ≫ 𝟙 B := by rw [Category.id_comp, Category.comp_id]
  have hs := core2_sigma_hom ι fbar' g (𝟙 B) (by rw [h, Category.comp_id]) ι₁ fbar₁' g₁ (𝟙 B₁)
    (by rw [h₁, Category.comp_id]) sP sP' gB gB wι wf wg wi q Y
  have hid := RamanujanPetersson.EtArithC1.bcCell_id (Λ := Λ) gB wi (((push g Λ).rightDerived q).obj Y)
  have e1 : (pull gB Λ).map ((EtPBC.EtMV.pushId Λ B).hom.app (((push g Λ).rightDerived q).obj Y)) =
      (bcCell Λ gB gB (𝟙 B) (𝟙 B₁) wi).app (((push g Λ).rightDerived q).obj Y) ≫
        (EtPBC.EtMV.pushId Λ B₁).hom.app _ := by
    rw [hid, Category.assoc, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  have n := (EtPBC.EtMV.pushId Λ B₁).hom.naturality (bcMorSq Λ sP gB g g₁ wg q Y)
  simp only [Functor.id_map] at n
  simp only [ambCore, Iso.trans_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [e1, Category.assoc, ← n, reassoc_of% hs]

end Amb

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Gen =====
section

/-!
# S4-EtCup-A, part 8 (STALK): the cup pairing of a general pairing

**`cupGen … tr F G e : R^1 f_! F ⊗ R^1 f_! G ⟶ T`** `:= tr ∘ R^2 f_!(e ∘ diagTens) ∘ diagRes ∘ ext11` for any
pairing `e : F ⊗ G ⟶ Λ`; `cupG` is `cupGen` with `G = F^∨` and `e = evU F` (`cupG_eq_cupGen`, by `rfl`).
Base change (STALK) is stated for `cupGen`: the fibre of `evU F` is a pairing `F_s ⊗ (F^∨)_s ⟶ Λ`, not `evU F_s`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtLpsi

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  (c : Cpt f) (hc : C2.IsTower K gS c.fbar)

/-- **The cup pairing of a pairing** `e : F ⊗ G ⟶ Λ`: `R^1 f_! F ⊗ R^1 f_! G ⟶ T`. -/
def cupGen {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (F G : EtSh Λ X)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hG : FreeClosedStalks Λ G)
    (e : F ⊗ G ⟶ unitSh Λ X) :
    (c.Rshriek Λ 1).obj F ⊗ (c.Rshriek Λ 1).obj G ⟶ T :=
  ext11 K Λ p l hl m hΛ gS c hc F G hF hM hG ≫ diagRes Λ c 2 (boxT Λ F G) ≫
    (c.Rshriek Λ 2).map (diagTens Λ F G ≫ e) ≫ tr

theorem cupG_eq_cupGen {T : EtSh Λ S} (tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T) (F : EtSh Λ X)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero ((c.Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ ((c.Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    cupG K Λ p l hl m hΛ gS c hc tr F hF hM hD =
      cupGen K Λ p l hl m hΛ gS c hc tr F (dualSh F) hF hM hD (evU F) := rfl

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Abs =====
section

/-!
# S4-EtCup-A, part 5: the absolute cup pairing on `A^1_K` (the same recipe over `Spec K`)

For `A1.cpt K` (the compactification `A^1_K ⊆ P^1_K` over `Spec K`, a tower by `C2.isTower_A1`):
* `trA : R^2 Γ_c(A^1_K, Λ) ⟶ Λ(-1)`: `R^2(Λ ≅ Λ(1))`, the absolute trace `C3.A1.rTrK` and `Λ ≅ Λ(-1)`;
* **`cupAbs M … : H^1_c(A^1_K, M) ⊗ H^1_c(A^1_K, M^∨) ⟶ Λ(-1)`** (sheaves on `Spec K`) `:= cupG` with `tr := trA`;
* `a4Abs`: its adjoint `H^1_c(A^1_K, M^∨) ⟶ Hom(H^1_c(A^1_K, M), Λ(-1))`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C3

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **The absolute cup pairing** `H^1_c(A^1_K, M) ⊗ H^1_c(A^1_K, M^∨) ⟶ Λ(-1)`. -/
def cupAbs (M : EtSh Λ (A1 K)) (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj M))
    (hM : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj M)) (hD : FreeClosedStalks Λ (dualSh M)) :
    ((A1.cpt K).Rshriek Λ 1).obj M ⊗ ((A1.cpt K).Rshriek Λ 1).obj (dualSh M) ⟶
      tw K Λ (l ^ m) (Spec (CommRingCat.of K)) (-1) :=
  cupG K Λ p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) (trA K Λ p l hl m hΛ) M hF hM hD

end RamanujanPetersson.EtCupA

end

end


