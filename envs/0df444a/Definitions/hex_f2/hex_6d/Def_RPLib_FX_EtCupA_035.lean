-- Prove2me | Definitions.hex_f2.hex_6d.Def_RPLib_FX_EtCupA_035
-- name    : RPLib_FX_EtCupA_035
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:39:35.605249+00:00
-- url     : https://prove2.me/theorems/f26d5b09-e0e8-533e-9a98-1c97880c1168
-- title:
--   The relative cup pairing of an open curve over a base, library file 035
-- statement:
--   File 035 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
--   * `S4.Def_RP_EtCupA_MEac`: S4-EtCup-A, STALK (K3, sheaf instance): `closedGen` as a base change morphism
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007
import Definitions.hex_48.hex_6b.Def_RPLib_FX_EtCupA_013
import Definitions.hex_6c.hex_d3.Def_RPLib_FX_EtCupA_015
import Definitions.hex_b6.hex_2f.Def_RPLib_FX_EtCupA_016
import Definitions.hex_e9.hex_54.Def_RPLib_FX_EtCupA_024

/-!
# The relative cup pairing of an open curve over a base, library file 035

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

* `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
* `S4.Def_RP_EtCupA_MEac`: S4-EtCup-A, STALK (K3, sheaf instance): `closedGen` as a base change morphism
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_PairPull =====
section

/-!
# S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change

For `gX : X' ⟶ X` over `gB : B' ⟶ B` (`hX : f' ≫ gB = gX ≫ f`), with `gXX : X' ×_{B'} X' ⟶ X ×_B X`:
* `pci'_congr_right` (`pci'_congr_left` and the `pullCongr_refl_*` lemmas are in `PairPullA`);
* `diagCoh`: the generic coherence for `Δ^* pr^*` (sections `d ≫ p = 𝟙`) under a base change square;
* `diagCoh'`: the same in the exact shape of the unfolded `fstCoh` goal (proofs implicit, plain objects);
* `pairPullGen`: generic P3 with all isos as variables (the instance abstracts `pullCompIso`/`pullCongr`);
* for any `γ` over `gX` (square proofs as arguments): `fstPull`, `sndPull`, `boxPull γ h1 h2 F G : γ^*(F ⊠ G) ⟶
  gX^*F ⊠ gX^*G`, `diagPull γ h E : gX^*Δ^*E ⟶ Δ'^*γ^*E` (plain components), `fstCoh`, `sndCoh`;
* **`pairPull`**: `gX^*(diagTens F G) ≫ pullTensMap = diagPull ≫ Δ'^*(boxPull) ≫ diagTens (gX^*F) (gX^*G)`;
* `pullPair e`: the pulled-back pairing `gX^*F ⊗ gX^*G ⟶ Λ`, and `pairPull_e` (the form STALK uses).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

section Coh

variable {Λ : Type} [CommRing Λ]

/-- **Coherence of `Δ^* pr^* ≅ 𝟙` under a base change square** (`d ≫ p = 𝟙`, `d' ≫ p' = 𝟙`). -/
theorem diagCoh {X' X P P' : Scheme.{0}} (a : X' ⟶ X) (d : X ⟶ P) (p : P ⟶ X) (d' : X' ⟶ P')
    (G : P' ⟶ P) (p' : P' ⟶ X') (h1 : d ≫ p = 𝟙 X) (h2 : d' ≫ p' = 𝟙 X') (h3 : a ≫ d = d' ≫ G)
    (h4 : G ≫ p = p' ≫ a) (F : EtSh Λ X) :
    (pullCompIso Λ a d).hom.app ((pull p Λ).obj F) ≫ (pull a Λ).map ((pullCompIso Λ d p).inv.app F ≫
      (pullCongr Λ h1).hom.app F ≫ (pullIdIso Λ X).hom.app F) =
    (pullCongr Λ h3).hom.app ((pull p Λ).obj F) ≫ (pullCompIso Λ d' G).hom.app ((pull p Λ).obj F) ≫
      (pull d' Λ).map ((pullCompIso Λ G p).inv.app F ≫ (pullCongr Λ h4).hom.app F ≫
        (pullCompIso Λ p' a).hom.app F) ≫
      (pullCompIso Λ d' p').inv.app ((pull a Λ).obj F) ≫ (pullCongr Λ h2).hom.app ((pull a Λ).obj F) ≫
        (pullIdIso Λ X').hom.app ((pull a Λ).obj F) := by
  have e0 : a = (a ≫ d) ≫ p := by rw [Category.assoc, h1, Category.comp_id]
  rw [← Iso.cancel_iso_hom_left ((pullCompIso' Λ (a ≫ d) p a e0).app F)]
  simp only [Iso.app_hom]
  trans 𝟙 _
  · -- the left side collapses
    have A1 := pullCompIso'_assoc (Λ := Λ) a d p (a ≫ d) (d ≫ p) a
      (by rw [h1, Category.comp_id]) rfl e0 rfl F
    rw [← pullCompIso_eq', ← pullCompIso_eq'] at A1
    rw [← Category.assoc, ← A1, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc,
      Functor.map_comp, ← Category.assoc,
      pci'_congr_right a a _ (Category.comp_id a).symm h1 F]
    exact pullIdIso_right a F
  · -- the right side collapses
    symm
    have A2 := pullCompIso'_assoc (Λ := Λ) d' G p (d' ≫ G) (G ≫ p) a
      (by rw [h4, ← Category.assoc, h2, Category.id_comp]) rfl (by rw [← h3]; exact e0) rfl F
    rw [← pullCompIso_eq', ← pullCompIso_eq'] at A2
    have A3 := pullCompIso'_assoc (Λ := Λ) d' p' a (d' ≫ p') (p' ≫ a) a
      (by rw [← Category.assoc, h2, Category.id_comp]) rfl (by rw [h2, Category.id_comp]) rfl F
    rw [← pullCompIso_eq', ← pullCompIso_eq'] at A3
    rw [← Category.assoc, pci'_congr_left p a e0 (by rw [← h3]; exact e0) h3 F, ← Category.assoc, ← A2,
      Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp_assoc,
      ← Category.assoc, pci'_congr_right d' a _ (by rw [← Category.assoc, h2, Category.id_comp]) h4 F,
      ← Category.assoc, A3, Category.assoc, Iso.hom_inv_id_app_assoc, ← Category.assoc,
      pci'_congr_left a a (by rw [h2, Category.id_comp]) (Category.id_comp a).symm h2 F]
    exact pullIdIso_left a F

/-- `diagCoh` in the exact shape of the unfolded `fstCoh`/`sndCoh` goals: the three composite blocks carry the
declared types of `diagFst`/`fstPull` (plain objects) and the proofs are implicit, so an instance unifies them
with the goal's (abstracted) proof terms and the kernel compares syntactically equal terms. -/
theorem diagCoh' {X' X P P' : Scheme.{0}} (a : X' ⟶ X) (d : X ⟶ P) (p : P ⟶ X) (d' : X' ⟶ P')
    (G : P' ⟶ P) (p' : P' ⟶ X') {h1 : d ≫ p = 𝟙 X} {h2 : d' ≫ p' = 𝟙 X'} {h3 : a ≫ d = d' ≫ G}
    {h4 : G ≫ p = p' ≫ a} (F : EtSh Λ X) :
    (pullCompIso Λ a d).hom.app ((pull p Λ).obj F) ≫ (pull a Λ).map
      ((pullCompIso Λ d p).inv.app F ≫ (pullCongr Λ h1).hom.app F ≫ (pullIdIso Λ X).hom.app F :
        (pull d Λ).obj ((pull p Λ).obj F) ⟶ F) =
    (pullCongr Λ h3).hom.app ((pull p Λ).obj F) ≫ (pullCompIso Λ d' G).hom.app ((pull p Λ).obj F) ≫
      (pull d' Λ).map ((pullCompIso Λ G p).inv.app F ≫ (pullCongr Λ h4).hom.app F ≫
        (pullCompIso Λ p' a).hom.app F :
          (pull G Λ).obj ((pull p Λ).obj F) ⟶ (pull p' Λ).obj ((pull a Λ).obj F)) ≫
      ((pullCompIso Λ d' p').inv.app ((pull a Λ).obj F) ≫ (pullCongr Λ h2).hom.app ((pull a Λ).obj F) ≫
        (pullIdIso Λ X').hom.app ((pull a Λ).obj F) :
          (pull d' Λ).obj ((pull p' Λ).obj ((pull a Λ).obj F)) ⟶ (pull a Λ).obj F) :=
  diagCoh a d p d' G p' h1 h2 h3 h4 F

end Coh

section PairGen

end PairGen

section Gen

end Gen

section Par

/-! The pulled-back structure for any `γ : X' ×_{B'} X' ⟶ X ×_B X` over `gX` (e.g. `gXX` or `(q.prod q).gX`);
the square proofs are arguments, so that they stay syntactic (no abstracted nested proofs). -/

variable (Λ : Type) [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'}
  (gX : X' ⟶ X) (γ : pullback f' f' ⟶ pullback f f)

theorem fstCoh {h : gX ≫ dg f = dg f' ≫ γ} {h1 : γ ≫ pullback.fst f f = pullback.fst f' f' ≫ gX}
    (F : EtSh Λ X) :
    (pullCompIso Λ gX (dg f)).hom.app ((pull (pullback.fst f f) Λ).obj F) ≫
      (pull gX Λ).map (diagFst Λ F) =
    (pullCongr Λ h).hom.app ((pull (pullback.fst f f) Λ).obj F) ≫
      (pullCompIso Λ (dg f') γ).hom.app ((pull (pullback.fst f f) Λ).obj F) ≫
      (pull (dg f') Λ).map (fstPull Λ gX γ h1 F) ≫ diagFst Λ ((pull gX Λ).obj F) := by
  unfold diagFst fstPull
  exact diagCoh' gX (dg f) (pullback.fst f f) (dg f') γ (pullback.fst f' f') F

theorem sndCoh {h : gX ≫ dg f = dg f' ≫ γ} {h2 : γ ≫ pullback.snd f f = pullback.snd f' f' ≫ gX}
    (G : EtSh Λ X) :
    (pullCompIso Λ gX (dg f)).hom.app ((pull (pullback.snd f f) Λ).obj G) ≫
      (pull gX Λ).map (diagSnd Λ G) =
    (pullCongr Λ h).hom.app ((pull (pullback.snd f f) Λ).obj G) ≫
      (pullCompIso Λ (dg f') γ).hom.app ((pull (pullback.snd f f) Λ).obj G) ≫
      (pull (dg f') Λ).map (sndPull Λ gX γ h2 G) ≫ diagSnd Λ ((pull gX Λ).obj G) := by
  unfold diagSnd sndPull
  exact diagCoh' gX (dg f) (pullback.snd f f) (dg f') γ (pullback.snd f' f') G

/-- **P3**: the diagonal restriction of an external product commutes with base change. -/
theorem pairPull (h : gX ≫ dg f = dg f' ≫ γ) (h1 : γ ≫ pullback.fst f f = pullback.fst f' f' ≫ gX)
    (h2 : γ ≫ pullback.snd f f = pullback.snd f' f' ≫ gX) (F G : EtSh Λ X) :
    (pull gX Λ).map (diagTens Λ F G) ≫ pullTensMap Λ gX F G =
      diagPull Λ gX γ h (boxT Λ F G) ≫ (pull (dg f') Λ).map (boxPull Λ gX γ h1 h2 F G) ≫
        diagTens Λ ((pull gX Λ).obj F) ((pull gX Λ).obj G) := by
  have c1 := fstCoh Λ gX γ (h := h) (h1 := h1) F
  have c2 := sndCoh Λ gX γ (h := h) (h2 := h2) G
  have hPa := pullTensMap_comp Λ gX (dg f) ((pull (pullback.fst f f) Λ).obj F)
    ((pull (pullback.snd f f) Λ).obj G)
  have hPd := pullTensMap_comp Λ (dg f') γ ((pull (pullback.fst f f) Λ).obj F)
    ((pull (pullback.snd f f) Λ).obj G)
  have hK := pullTensMap_congr Λ h ((pull (pullback.fst f f) Λ).obj F) ((pull (pullback.snd f f) Λ).obj G)
  unfold diagPull diagTens boxPull
  obtain ⟨Pa, ePa⟩ : ∃ T, T = pullCompIso Λ gX (dg f) := ⟨_, rfl⟩
  obtain ⟨Pd, ePd⟩ : ∃ T, T = pullCompIso Λ (dg f') γ := ⟨_, rfl⟩
  obtain ⟨K, eK⟩ : ∃ T, T = pullCongr Λ h := ⟨_, rfl⟩
  rw [← ePa, ← ePd, ← eK] at c1 c2 ⊢
  rw [← ePa] at hPa
  rw [← ePd] at hPd
  rw [← eK] at hK
  exact pairPullGen Λ Pa Pd K (diagFst Λ F) (diagSnd Λ G) (fstPull Λ gX γ h1 F) (sndPull Λ gX γ h2 G)
    (diagFst Λ ((pull gX Λ).obj F)) (diagSnd Λ ((pull gX Λ).obj G)) hPa hPd hK c1 c2

/-- **P3, pairing form**. -/
theorem pairPull_e (h : gX ≫ dg f = dg f' ≫ γ) (h1 : γ ≫ pullback.fst f f = pullback.fst f' f' ≫ gX)
    (h2 : γ ≫ pullback.snd f f = pullback.snd f' f' ≫ gX) {F G : EtSh Λ X} (e : F ⊗ G ⟶ unitSh Λ X) :
    (pull gX Λ).map (diagTens Λ F G ≫ e) ≫ (pullUnit Λ gX).inv =
      diagPull Λ gX γ h (boxT Λ F G) ≫ (pull (dg f') Λ).map (boxPull Λ gX γ h1 h2 F G) ≫
        diagTens Λ ((pull gX Λ).obj F) ((pull gX Λ).obj G) ≫ pullPair Λ gX e := by
  rw [← reassoc_of% (pairPull Λ gX γ h h1 h2 F G), pullPair, IsIso.hom_inv_id_assoc, Functor.map_comp,
    Category.assoc]

end Par

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MEac =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): `closedGen` as a base change morphism

`extU_open`, `extU_closed`, **`bcU_closed`**: at `gX = 𝟙`, `gZ = 𝟙` the data of `bcU_bcS` is the closed part `closedGen`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

section Closed

variable {X N P' P B' B : Scheme.{0}} (gP : P' ⟶ P) [IsClosedImmersion gP] (gB : B' ⟶ B) [IsClosedImmersion gB]
  (j : X ⟶ N) [IsOpenImmersion j] (i : N ⟶ P) [IsClosedImmersion i] (g : P ⟶ B)
  (i' : N ⟶ P') [IsClosedImmersion i'] (g' : P' ⟶ B')
  (sqj : IsPullback (𝟙 X) j j (𝟙 N)) (sqi : IsPullback (𝟙 N) i' i gP) (hc : i' ≫ gP = i) (hw : gP ≫ g = g' ≫ gB)

/-- `bcS` data at `gX = 𝟙`, `gZ = 𝟙` is the closed part of `keyIso`. -/
theorem bcU_closed (n : ℕ) (F : EtSh Λ X) :
    (pull gB Λ).map (closedGen i' gP i hc g g' gB hw n ((lsh j Λ).obj F)).hom ≫
        (pullAdj gB Λ).counit.app (((push g' Λ).rightDerived n).obj ((push i' Λ).obj ((lsh j Λ).obj F))) =
      cmR ((push g' Λ).rightDerived n) (bcMorSq Λ gP gB g g' hw.symm n ((push i Λ).obj ((lsh j Λ).obj F)))
        (extU (𝟙 X) rfl (𝟙 N) gP j i j i' sqj sqi F) := by
  rw [closedGen_chi (Λ := Λ) i' gP i hc g g' gB hw sqi.w.symm n ((lsh j Λ).obj F)]
  exact cmR_of _ _ (extU_closed gP j i i' sqj sqi F)

end Closed

end RamanujanPetersson.EtCupA

end

end


