-- Prove2me | Definitions.hex_34.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_IsAcyclicSpace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_IsAcyclicSpace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:47:21.257703+00:00
-- url     : https://prove2.me/theorems/345dcaaf-233c-595e-9658-e2db16d307d4
-- title:
--   Is Acyclic Space
-- statement:
--   Definitions and structural lemmas for Is Acyclic Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/IsAcyclicSpace.lean

import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory unitInterval
open scoped Topology
namespace UpperTheory.V.KL
abbrev ZZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
abbrev singC (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ := (TopCat.toSSet.obj X).chainComplex ZZ
abbrev singH (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ := (TopCat.toSSet.obj X).homology ZZ n
abbrev singHMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : singH X n ⟶ singH Y n :=
  SSet.homologyMap (TopCat.toSSet.map f) ZZ n
def IsAcyclicSpace (F : TopCat.{0}) : Prop :=
  PathConnectedSpace F ∧ ∀ n : ℕ, Limits.IsZero (singH F (n + 1))
def hoFib {X Y : TopCat.{0}} (f : X ⟶ Y) (y : Y) : TopCat.{0} :=
  TopCat.of {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}
structure IsConnCW (X : TopCat.{0}) : Prop where
  t2 : T2Space X
  cw : Nonempty (Topology.CWComplex (Set.univ : Set X))
  conn : PathConnectedSpace X
def BG (G : Type) [Group G] : TopCat.{0} := SSet.toTop.obj (nerve (SingleObj G))
structure PlusOf (B : TopCat.{0}) where

  X : TopCat.{0}
  connCW : IsConnCW X

  q : B ⟶ X

  b : B
  acyclic : IsAcyclicSpace (hoFib q (q b))
  ker_eq : (FundamentalGroup.map q.hom b).ker = commutator (FundamentalGroup B b)
abbrev Plus (R : Type) [CommRing R] : Type 1 := PlusOf (BG (GLinf R))
abbrev PlusOf.pt {B : TopCat.{0}} (M : PlusOf B) : M.X := M.q M.b
abbrev PlusOf.K {B : TopCat.{0}} (M : PlusOf B) (n : ℕ) : Type := HomotopyGroup.Pi n M.X M.pt
example (R : Type) [CommRing R] (M : Plus R) (n : ℕ) : Group (M.K (n + 1)) := inferInstance
example (R : Type) [CommRing R] (M : Plus R) (n : ℕ) : AddCommGroup (Additive (M.K (2 * n + 2))) := inferInstance
end UpperTheory.V.KL
end


