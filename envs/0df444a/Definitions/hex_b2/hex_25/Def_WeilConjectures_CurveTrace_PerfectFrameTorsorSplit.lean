-- Prove2me | Definitions.hex_b2.hex_25.Def_WeilConjectures_CurveTrace_PerfectFrameTorsorSplit
-- name    : WeilConjectures_CurveTrace_PerfectFrameTorsorSplit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:01.795836+00:00
-- url     : https://prove2.me/theorems/b22550c3-5811-517e-a385-bcdb32d41823
-- title:
--   A frame cover times itself splits into graphs of deck transformations
-- statement:
--   - `square R` $=P\times_UP$ with projections `first`, `second`; `difference R`: the locally constant $\operatorname{Aut}M$-valued difference of the two frames.
--   - `graph R e`: the graph of the deck transformation of $e$, an open immersion (instance); `piece R e`, `inclusion`: the locus where the difference is $e$; `projection`, `inverse`, `pieceIso`: that piece is isomorphic to $P$.
--   - The pieces cover $P\times_UP$ and are pairwise disjoint.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV): finite locally constant sheaves are represented by finite étale morphisms, p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_6a.hex_8c.Def_WeilConjectures_CurveTrace_LccFrameDescent
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A frame cover times itself splits into graphs of deck transformations -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
open WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace.FrameCover.Split

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] {U : X.Etale}
  (R : RelRepr L M U)

/-- The fibre product of the frame cover with itself. -/
abbrev square : X.Etale := pullback R.π R.π

/-- The first projection of the fibre square. -/
abbrev first : square R ⟶ R.P := pullback.fst R.π R.π
/-- The second projection of the fibre square. -/
abbrev second : square R ⟶ R.P := pullback.snd R.π R.π

/-- The difference of the two pulled-back frames, as a locally constant function. -/
def difference : LocallyConstant (square R).left (AddAut M) :=
  dlt (R.frame.restrict (first R)) (R.frame.restrict (second R))

/-- The graph of a deck transformation. -/
def graph (e : AddAut M) : R.P ⟶ square R :=
  pullback.lift (𝟙 R.P) (deck R e) (by simp)

omit [Finite M] in
@[reassoc (attr := simp)] theorem graph_first (e : AddAut M) :
    graph R e ≫ first R = 𝟙 R.P := pullback.lift_fst _ _ _

omit [Finite M] in
@[reassoc (attr := simp)] theorem graph_second (e : AddAut M) :
    graph R e ≫ second R = deck R e := pullback.lift_snd _ _ _

theorem difference_graph (e : AddAut M) :
    lcComap (graph R e) (difference R) = LocallyConstant.const R.P.left e := by
  rw [difference, ← dlt_frRes]
  apply dlt_eq
  rw [frSmul_const, frRes_frRes, frRes_frRes, graph_first, graph_second, frRes_id, deck_frame]

/-- The locus of the fibre square where the difference is `e`. -/
abbrev piece (e : AddAut M) : X.Etale := pcObj (difference R) e
/-- The inclusion of a piece into the fibre square. -/
abbrev inclusion (e : AddAut M) : piece R e ⟶ square R := pcHom (difference R) e

/-- The projection of a piece to the frame cover. -/
def projection (e : AddAut M) : piece R e ⟶ R.P := inclusion R e ≫ first R

/-- The inverse of the projection of a piece. -/
def inverse (e : AddAut M) : R.P ⟶ piece R e :=
  liftPc (difference R) e (graph R e)
    (fun p => congrArg (fun f : LocallyConstant R.P.left (AddAut M) => f p)
      (difference_graph R e))

@[reassoc (attr := simp)] theorem inverse_inclusion (e : AddAut M) :
    inverse R e ≫ inclusion R e = graph R e := liftPc_pcHom _ _ _ _

@[reassoc (attr := simp)] theorem inverse_projection (e : AddAut M) :
    inverse R e ≫ projection R e = 𝟙 R.P := by simp [projection]

theorem projection_inverse (e : AddAut M) :
    projection R e ≫ inverse R e = 𝟙 (piece R e) := by
  have : Mono (inclusion R e) := by
    apply (etaleToScheme X).mono_of_mono_map
    change Mono (pcOpen (difference R) e).ι
    infer_instance
  apply (cancel_mono (inclusion R e)).1
  rw [Category.assoc, inverse_inclusion, Category.id_comp]
  apply pullback.hom_ext
  · simp [projection]
  · simp only [Category.assoc, graph_second]
    exact (difference_piece R (first R) (second R) pullback.condition.symm e).symm

/-- A piece of the fibre square is isomorphic to the frame cover. -/
def pieceIso (e : AddAut M) : piece R e ≅ R.P where
  hom := projection R e
  inv := inverse R e
  hom_inv_id := projection_inverse R e
  inv_hom_id := inverse_projection R e

@[reassoc (attr := simp)] theorem projection_graph (e : AddAut M) :
    projection R e ≫ graph R e = inclusion R e := by
  rw [← inverse_inclusion, ← Category.assoc, projection_inverse, Category.id_comp]

theorem graph_range (e : AddAut M) :
    Set.range (graph R e).left = Set.range (inclusion R e).left := by
  apply Set.Subset.antisymm
  · rintro p ⟨x, rfl⟩
    exact ⟨(inverse R e).left x,
      congrArg (fun f : R.P ⟶ square R => f.left x) (inverse_inclusion R e)⟩
  · rintro p ⟨x, rfl⟩
    exact ⟨(projection R e).left x,
      congrArg (fun f : piece R e ⟶ square R => f.left x) (projection_graph R e)⟩

/-- The graph of a deck transformation is an open immersion. Registered as an instance. -/
instance graph_isOpenImmersion (e : AddAut M) : IsOpenImmersion (graph R e).left := by
  have h : (graph R e).left = (inverse R e).left ≫ (inclusion R e).left :=
    (congrArg (fun f : R.P ⟶ square R => f.left) (inverse_inclusion R e)).symm
  rw [h]
  have : IsIso (inverse R e).left := by
    change IsIso ((etaleToScheme X).map (pieceIso R e).inv)
    infer_instance
  have : IsOpenImmersion (inclusion R e).left := by
    change IsOpenImmersion (pcOpen (difference R) e).ι
    infer_instance
  infer_instance

theorem pieces_cover (p : (square R).left) :
    ∃ e, p ∈ Set.range (inclusion R e).left := pc_cover (difference R) p

theorem pieces_disjoint (e f : AddAut M) (hef : e ≠ f) :
    Disjoint (Set.range (inclusion R e).left) (Set.range (inclusion R f).left) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, hx⟩ ⟨y, hy⟩
  apply hef
  exact (apply_pcHom (difference R) e x).symm.trans
    ((congrArg (difference R) (hx.trans hy.symm)).trans (apply_pcHom (difference R) f y))

end WeilConjectures.CurveTrace.FrameCover.Split


