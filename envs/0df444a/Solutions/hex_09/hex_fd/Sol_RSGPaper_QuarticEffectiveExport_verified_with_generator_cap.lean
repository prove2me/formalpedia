-- Prove2me | solution 1 for RSGPaper.QuarticEffectiveExport.verified_with_generator_cap
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T21:15:10.210441+00:00
-- url     : https://prove2.me/submissions/0e74415c-e7c6-4185-ab56-74ecbccb686c

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Theorems.hex_8c.hex_75.Thm_RSGPaper_QuarticEffectiveExport_base_generates
import Theorems.hex_21.hex_42.Thm_RSGPaper_QuarticEffectiveGraph_shape
import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_81.hex_40.Thm_RSGPaper_QuarticEffectiveExport_generates
import Theorems.hex_88.hex_8a.Thm_RSGPaper_QuarticEffectiveGraph_structure_of_graph
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Group.Subgroup.Map
import Theorems.hex_76.hex_79.Thm_RSGPaper_QuarticEffectiveExport_verified

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
namespace RSGPaper.EIGGraphWord
open RSGRecognition
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
def conjugate (e : G ≃g H) : GraphAut G →* GraphAut H where
  toFun f := ⟨e.symm.toEquiv.trans (f.val.trans e.toEquiv), fun x y =>
    e.map_rel_iff.trans ((f.property _ _).trans e.symm.map_rel_iff)⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact e.apply_symm_apply x
  map_mul' f g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e (f.val (g.val (e.symm x))) = e (f.val (e.symm (e (g.val (e.symm x)))))
    rw [e.symm_apply_apply]
end RSGPaper.EIGGraphWord
namespace RSGPaper.QuarticVertexNumbers
open RSGRecognition
variable {U : Type}
def graphIso (ch : BinaryChart U) (G : SimpleGraph U) : G ≃g graph ch G where
  toEquiv := vertexIndex ch
  map_rel_iff' := by
    intro u v
    change G.Adj ((vertexIndex ch).symm (vertexIndex ch u)) ((vertexIndex ch).symm (vertexIndex ch v)) ↔ G.Adj u v
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
end RSGPaper.QuarticVertexNumbers
namespace RSGPaper.SystemRelabel
open RSGRecognition EIGGraphWord
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
def autEquiv (e : G ≃g H) : GraphAut G ≃* GraphAut H :=
  { conjugate e with
    invFun := conjugate e.symm
    left_inv := by
      intro g
      apply Subtype.ext
      apply Equiv.ext
      intro x
      change e.symm (e (g.val (e.symm (e x)))) = g.val x
      rw [e.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      intro g
      apply Subtype.ext
      apply Equiv.ext
      intro x
      change e (e.symm (g.val (e (e.symm x)))) = g.val x
      rw [e.apply_symm_apply,e.apply_symm_apply] }
def permHom (e : V ≃ W) : Equiv.Perm V →* Equiv.Perm W where
  toFun := e.permCongr
  map_one' := by
    apply Equiv.ext
    intro x
    exact e.apply_symm_apply x
  map_mul' f g := by
    apply Equiv.ext
    intro x
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    rw [e.symm_apply_apply]
theorem group_image (e : G ≃g H) : (GraphAut G).map (permHom e.toEquiv) = GraphAut H := by
  apply le_antisymm
  · rintro g ⟨u,inside,rfl⟩
    exact (autEquiv e ⟨u,inside⟩).property
  · intro g inside
    obtain ⟨u,eq⟩ := (autEquiv e).surjective ⟨g,inside⟩
    exact ⟨u.val,u.property,congrArg Subtype.val eq⟩
theorem generator_image (e : G ≃g H) (gs : List (Equiv.Perm V))
    (generates : Subgroup.closure {g | g ∈ gs} = GraphAut G) :
    Subgroup.closure {g | g ∈ gs.map e.toEquiv.permCongr} = GraphAut H := by
  have image : {g | g ∈ gs.map e.toEquiv.permCongr} = permHom e.toEquiv '' {g | g ∈ gs} := by
    ext g
    exact List.mem_map
  rw [image,← MonoidHom.map_closure,generates,group_image]
end RSGPaper.SystemRelabel
namespace RSGPaper.QuarticGraphSize

open QuarticGraphSteps QuarticGraphColors QuarticPalette QuarticColoredChart QuarticChannelLayout


theorem sum_width (n : ℕ) : (∑ i : Factor, width (fun _ => n) i) = 14*n+2 := by
  rw [Fintype.sum_sum_type]
  simp [width, Finset.sum_const, Fintype.card_prod]

theorem cube_card (n : ℕ) : Fintype.card (Pos n) = 2^n := by
  simp only [Pos,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem product_order (d r : ℕ) :
    Fintype.card (Vertex (fun _ => d) (fun _ => r)) = 2^(14*(d+r)+4) := by
  rw [Fintype.card_congr (chart (fun _ => d) (fun _ => r)).coord]
  change Fintype.card (Pos (∑ i : Factor, width (fun _ => d) i) ×
    Pos (∑ i : Factor, width (fun _ => r) i)) = _
  rw [Fintype.card_prod,cube_card,cube_card,← pow_add,sum_width,sum_width]
  congr 1
  omega

theorem order_from_side (side : ℕ) : Fintype.card (Vertex
    (fun _ => positionWidth (firstWidth side)) (fun _ => labelWidth (dataWidth side) (firstWidth side))) =
    2^coloredExponent side := by
  rw [product_order]
  congr 1
  unfold labelWidth positionWidth firstWidth nativeWidth fieldWidth coloredExponent
  omega

end RSGPaper.QuarticGraphSize
namespace RSGPaper.QuarticGraphReduction

open RSGRecognition QuarticGuardTable QuarticSufficiency QuarticCanonicalWitness
open QuarticGraphSize QuarticCanonicalProfiles QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction ColorRemovalAutomorphisms

variable {side : ℕ}

open QuarticCompiledPalette (VertexAt)

theorem graph_order (side : ℕ) :
    Fintype.card (ColorRemovalGraph.Vertex (VertexAt side) (labelDimension side)) =
      2^(17*coloredExponent side+1) := by
  change Fintype.card (VertexAt side × (Bool × Pos (labelDimension side))) = _
  rw [Fintype.card_prod,order_from_side,Fintype.card_prod,Fintype.card_bool,QuarticGraphSize.cube_card]
  have middle : 2*(2 : ℕ)^labelDimension side = 2^(1+labelDimension side) := by
    rw [pow_add,pow_one]
  rw [middle,← pow_add]
  apply congrArg (fun e : ℕ => (2 : ℕ)^e)
  change coloredExponent side + (1+16*coloredExponent side) = 17*coloredExponent side+1
  omega

end RSGPaper.QuarticGraphReduction

namespace RSGPaper.ColorRemovalGroup.SideAction
variable {t : ℕ}
@[ext] theorem extensionality {a b : SideAction t} (side : a.swap = b.swap)
    (labels : a.offset = b.offset) : a = b := by
  cases a
  cases b
  cases side
  cases labels
  rfl
theorem mul_offset (a b : SideAction t) (s : Bool) :
    (a*b).offset s = b.offset s + a.offset (s ^^ b.swap) := rfl
end RSGPaper.ColorRemovalGroup.SideAction
namespace RSGPaper.QuarticLiftGenerators

open RSGRecognition ColorRemovalGraph ColorRemovalAction ColorRemovalGroup ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}


private def liftSide : SideAction t →* Equiv.Perm (Vertex U t) where
  toFun a := a.on 1
  map_one' := SideAction.one_on
  map_mul' a b := by simpa only [mul_one] using SideAction.mul_on a b (1 : Equiv.Perm U) 1

theorem generate_from_closure (B : Palette U c) (S : Fin c → Finset (Pos t))
    (e : colored B × SideAction t ≃* GraphAut (graph B S)) (reads : ∀ p, (e p).val = p.2.on p.1.val)
    (base : List (Equiv.Perm U)) (sides : List (SideAction t))
    (base_generates : Subgroup.closure {g | g ∈ base} = colored B)
    (side_generates : Subgroup.closure {a | a ∈ sides} = ⊤) :
    Subgroup.closure {g | g ∈ generators base sides} = GraphAut (graph B S) := by
  let H := Subgroup.closure {g | g ∈ generators base sides}
  have base_mem (g : Equiv.Perm U) (present : g ∈ base) : g ∈ colored B := by
    rw [← base_generates]
    exact Subgroup.subset_closure present
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g present
    change g ∈ generators base sides at present
    rcases List.mem_append.mp present with left | right
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp left
      let p : colored B × SideAction t := (⟨q,base_mem q mem⟩,1)
      have belongs := (e p).property
      rw [reads p] at belongs
      exact belongs
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp right
      let p : colored B × SideAction t := (1,a)
      have belongs := (e p).property
      rw [reads p] at belongs
      exact belongs
  · have in_base : colored B ≤ H.comap lift := by
      rw [← base_generates]
      apply (Subgroup.closure_le _).mpr
      intro g present
      change lift g ∈ H
      exact Subgroup.subset_closure (List.mem_append_left _ (List.mem_map_of_mem present))
    have in_side : (⊤ : Subgroup (SideAction t)) ≤ H.comap liftSide := by
      rw [← side_generates]
      apply (Subgroup.closure_le _).mpr
      intro a present
      change a.on 1 ∈ H
      exact Subgroup.subset_closure (List.mem_append_right _ (List.mem_map_of_mem present))
    intro g present
    let p := e.symm ⟨g,present⟩
    have eq : g = p.2.on p.1.val := by
      rw [← reads p]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g,present⟩).symm
    have a : lift p.1.val ∈ H := in_base p.1.property
    have b : p.2.on (1 : Equiv.Perm U) ∈ H := in_side (Subgroup.mem_top p.2)
    rw [eq]
    have both := H.mul_mem a b
    change (1 : SideAction t).on p.1.val * p.2.on 1 ∈ H at both
    rw [← SideAction.mul_on,one_mul,mul_one] at both
    exact both

end RSGPaper.QuarticLiftGenerators
namespace RSGPaper.QuarticGeneratorEmit

open QuarticGraphSteps QuarticGraphColors QuarticPalette QuarticProfileKernel QuarticRootAction
open QuarticProfileMatrix QuarticEffectiveSteps QuarticLabelAction ColorRemovalAction
open RSGRecognition EIGLinearSystem EIGSiteChecks

variable {d r : ℕ}
open ColorRemovalGroup (SideAction)
open ColorRemovalGroup.SideAction (crossing preserving)

theorem coloredGenerators_length_le (fuel : Word) (E : Address (fun _ => d) (fun _ => r) ≃ Fin fuel.length)
    (R : Rules (fun _ => d) (fun _ => r)) (steps : List (Step (fun _ => d))) :
    (coloredGenerators fuel E R steps).length ≤ 2^(14*d+2) + fuel.length := by
  unfold coloredGenerators QuarticGenerators.generators kernelProfiles QuarticKernelRuntime.generators
  simp only [List.length_append, List.length_map, positions, cubes, List.length_ofFn]
  exact Nat.add_le_add_left ((List.length_filter_le _ _).trans_eq List.length_range) _

theorem side_generates (t : ℕ) : Subgroup.closure {a | a ∈ sideActionsWithCap t} = ⊤ := by
  let H := Subgroup.closure {a | a ∈ sideActionsWithCap t}
  apply le_antisymm le_top
  rintro ⟨swap, offset⟩ _
  have left : preserving true (offset false) ∈ H := by
    apply Subgroup.subset_closure
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (mem_cubes _ _)))
  have right : preserving false (offset true) ∈ H := by
    apply Subgroup.subset_closure
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (mem_cubes _ _)))
  have swap_mem : (crossing 0 : SideAction t) ∈ H := Subgroup.subset_closure List.mem_cons_self
  let translation := preserving true (offset false) * preserving false (offset true)
  have translation_mem : translation ∈ H := H.mul_mem left right
  cases swap
  · have eq : (⟨false, offset⟩ : SideAction t) = translation := by
      refine SideAction.extensionality rfl ?_
      funext s
      cases s <;> simp [translation, SideAction.mul_offset, preserving]
    exact eq.symm ▸ translation_mem
  · have eq : (⟨true, offset⟩ : SideAction t) = crossing 0 * translation := by
      refine SideAction.extensionality rfl ?_
      funext s
      cases s <;> simp [translation, SideAction.mul_offset, preserving, crossing]
    exact eq.symm ▸ H.mul_mem swap_mem translation_mem

theorem sideActions_length (t : ℕ) : (sideActionsWithCap t).length = 2 * 2^t + 1 := by
  simp [sideActionsWithCap, cubes, two_mul]

end RSGPaper.QuarticGeneratorEmit
namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition QuarticEffectiveGraph QuarticGraphReduction QuarticCanonicalProfiles
open QuarticGuardTable QuarticGraphSteps QuarticEffectiveSteps QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout QuarticLabelAction ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}


theorem generates_with_cap (clauses : List (Clause side)) (labels fuel : Word)
    (labelWidth : labels.length = 2^labelDimension side) (width : fuel.length = TableWidth side) :
    Subgroup.closure {g | g ∈ generatorsWithCap clauses fuel width} = GraphAut (graph labels clauses) := by
  obtain ⟨_,_,_,⟨action,reads⟩,_,_⟩ := shape labels clauses labelWidth
  exact QuarticLiftGenerators.generate_from_closure (palette clauses) (plants labels clauses) action reads _ _
    (base_generates clauses fuel width) (QuarticGeneratorEmit.side_generates _)

theorem size (side : ℕ) : vertexCount side = 2^(17*QuarticGraphSize.coloredExponent side+1) := by
  have card := Fintype.card_congr (QuarticVertexNumbers.vertexIndex (chart side))
  rw [Fintype.card_fin,graph_order] at card
  exact card.symm

private theorem base_generators_length (clauses : List (Clause side)) (fuel : Word)
    (width : fuel.length = TableWidth side) :
    (baseGenerators clauses fuel width).length ≤ 2^QuarticGraphSize.coloredExponent side := by
  let d := posWidth side
  let r := labWidth side
  let P := 14*d+2
  let L := 14*r+2
  have count : (baseGenerators clauses fuel width).length ≤ 2^P + tableWidth d r := by
    have bound := QuarticGeneratorEmit.coloredGenerators_length_le fuel
      ((codedAddresses d r).trans (finCongr width.symm))
      (QuarticCompiledPalette.rules (operations side) clauses)
      (validSteps (QuarticCompiledPalette.directions (operations side)) clauses)
    exact bound.trans_eq (congrArg (fun len => 2^P + len) width)
  have capped : tableWidth d r ≤ 2^P * L := by
    have positions_le : (2 : ℕ)^d ≤ 2^P := Nat.pow_le_pow_right (by decide) (by dsimp [P]; omega)
    have two_le : (2 : ℕ) ≤ 2^P := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ P by dsimp [P]; omega)
    calc
      _ ≤ 14*(2^P*r) + 2^P*2 := Nat.add_le_add
        (Nat.mul_le_mul_left 14 (Nat.mul_le_mul_right r positions_le))
        (Nat.mul_le_mul_right 2 two_le)
      _ = _ := by dsimp [L]; ring
  calc
    _ ≤ 2^P + 2^P*L := count.trans (Nat.add_le_add_left capped _)
    _ = 2^P * (L+1) := by ring
    _ ≤ 2^P * 2^L := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    _ = _ := by
      rw [← pow_add]
      have exponent : P + L = 14*(d+r)+4 := by dsimp [P, L]; omega
      rw [exponent, ← QuarticGraphSize.product_order, QuarticGraphSize.order_from_side]

theorem numberedGenerators_length (clauses : List (Clause side)) (fuel : Word)
    (width : fuel.length = TableWidth side) :
    (numberedGeneratorsWithCap clauses fuel width).length ≤ vertexCount side := by
  let e := QuarticGraphSize.coloredExponent side
  let b : ℕ := 2^e
  let s : ℕ := 2^labelDimension side
  have large : 3 ≤ b := by
    have exponent : 2 ≤ e := by dsimp [e, QuarticGraphSize.coloredExponent]; omega
    exact (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) exponent)
  have positive : 1 ≤ s := Nat.pow_pos (by decide : 0 < (2 : ℕ))
  have order : vertexCount side = b * s * 2 := by
    calc
      vertexCount side = 2^(17*e+1) := size side
      _ = 2^(e+labelDimension side+1) := by
        apply congrArg (fun power : ℕ => (2 : ℕ)^power)
        change 17*e+1 = e+16*e+1
        omega
      _ = b*s*2 := (pow_succ (2 : ℕ) (e+labelDimension side)).trans
        (congrArg (fun x : ℕ => x*2) (pow_add (2 : ℕ) e (labelDimension side)))
  have base_le : (baseGenerators clauses fuel width).length ≤ b * s :=
    (base_generators_length clauses fuel width).trans (by simpa using Nat.mul_le_mul_left b positive)
  have sides_le : (QuarticGeneratorEmit.sideActionsWithCap (labelDimension side)).length ≤ b * s := by
    rw [QuarticGeneratorEmit.sideActions_length]
    change 2*s+1 ≤ b*s
    exact (show 2*s+1 ≤ 3*s by omega).trans (Nat.mul_le_mul_right s large)
  calc
    _ ≤ b*s+b*s := by
      simpa only [numberedGeneratorsWithCap, generatorsWithCap, QuarticLiftGenerators.generators,
        List.length_append, List.length_map] using Nat.add_le_add base_le sides_le
    _ = b*s*2 := (Nat.mul_two _).symm
    _ = vertexCount side := order.symm

end RSGPaper.QuarticEffectiveExport
namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition QuarticEffectiveGraph QuarticGraphReduction QuarticCanonicalProfiles
open QuarticGuardTable QuarticGraphSteps QuarticEffectiveSteps QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout QuarticLabelAction ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}


theorem verified_with_generator_cap (clauses : List (Clause side)) (labels fuel : Word)
    (labelWidth : labels.length = 2^labelDimension side) (width : fuel.length = TableWidth side)
    (positive : 0 < side) (active : QuarticCanonicalWitness.NonemptyClauses clauses) :
    let G := numbered clauses labels
    let C := numberedChart side
    let gs := numberedGeneratorsWithCap clauses fuel width
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
      HasSystem G .vertex ∧ HasSystem G .edge ∧ (∀ g ∈ GraphAut G, InChart C g) ∧
      Subgroup.closure {g | g ∈ gs} = GraphAut G ∧
      (IsRSG G ↔ ∃ w, QuarticSufficiency.Satisfies clauses w) ∧ gs.length ≤ vertexCount side := by
  obtain ⟨conn,trans,bip,prime,two,nil,vertex,edge,charted,_,sat⟩ :=
    verified clauses labels fuel labelWidth width positive active
  have group := generates_with_cap clauses labels fuel labelWidth width
  have generated := SystemRelabel.generator_image (QuarticVertexNumbers.graphIso (chart side) (graph labels clauses))
    (generatorsWithCap clauses fuel width) group
  exact ⟨conn,trans,bip,prime,two,nil,vertex,edge,charted,generated,sat,numberedGenerators_length clauses fuel width⟩

end RSGPaper.QuarticEffectiveExport


theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (labels fuel : RSGRecognition.Word),
  List.length labels = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    ∀ (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
      0 < side →
        RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
          have G := RSGPaper.QuarticEffectiveExport.numbered clauses labels;
          have C := RSGPaper.QuarticEffectiveExport.numberedChart side;
          have gs := RSGPaper.QuarticEffectiveExport.numberedGeneratorsWithCap clauses fuel width;
          G.Connected ∧
            RSGPaper.IsVertexTransitive G ∧
              G.IsBipartite ∧
                RSGPaper.NoNontrivialModule G ∧
                  IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                    Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                        RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                          (∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart C g) ∧
                            Subgroup.closure
                                  {g : Equiv.Perm (Fin (RSGPaper.QuarticEffectiveExport.vertexCount side)) | g ∈ gs} =
                                RSGRecognition.GraphAut G ∧
                              (RSGRecognition.IsRSG G ↔
                                ∃ (w :
                                  RSGPaper.QuarticGraphSteps.Channel →
                                    RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
                                  RSGPaper.QuarticSufficiency.Satisfies clauses w) ∧ gs.length ≤ RSGPaper.QuarticEffectiveExport.vertexCount side := by
  exact RSGPaper.QuarticEffectiveExport.verified_with_generator_cap
