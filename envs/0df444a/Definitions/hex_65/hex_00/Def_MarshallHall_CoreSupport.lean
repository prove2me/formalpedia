-- Prove2me | Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
-- name    : MarshallHall_CoreSupport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:08:03.842432+00:00
-- url     : https://prove2.me/theorems/6500a6cc-cc02-5dea-9ac4-e53b581e5c82
-- title:
--   Core Support
-- statement:
--   Definitions and structural lemmas for Core Support, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
namespace MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
theorem _p2m_inst_isIso_of_symm {a b : Symmetrify (IsFreeGroupoid.Generators G)}
    (f : (show IsFreeGroupoid.Generators G from b) ⟶ (show IsFreeGroupoid.Generators G from a)) :
    @IsIso G inferInstance (show G from b) (show G from a) (IsFreeGroupoid.of f) :=
  let h : ((show G from b) ⟶ (show G from a)) := IsFreeGroupoid.of f
  inferInstanceAs (IsIso h)
attribute [local instance] _p2m_inst_isIso_of_symm
def symPathHom {a : Symmetrify (IsFreeGroupoid.Generators G)} :
    ∀ {b : Symmetrify (IsFreeGroupoid.Generators G)},
      Path a b → ((show G from a) ⟶ b)
  | _, Path.nil => 𝟙 _
  | _, Path.cons p e =>
      symPathHom p ≫ Sum.recOn e
        (fun f => IsFreeGroupoid.of f)
        (fun f => inv (IsFreeGroupoid.of f))
def basisSupport {T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    (P : Set (Quiver.Total (IsFreeGroupoid.Generators G))) :
    Set ((wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ :
      Set (Quiver.Total (IsFreeGroupoid.Generators G))) :=
  {e | e.1 ∈ P}
def forgetSubquiverPath {V : Type u} [Quiver V] {P : WideSubquiver V}
    {a b : P} : @Path P P.quiver a b → @Path V inferInstance (a : V) (b : V)
  | Path.nil => Path.nil
  | Path.cons p e => Path.cons (forgetSubquiverPath p) e.1
def positiveEdgeOfSym {a b : Symmetrify (IsFreeGroupoid.Generators G)}
    (e : a ⟶ b) : Quiver.Total (IsFreeGroupoid.Generators G) :=
  match e with
  | Sum.inl f => ⟨a, b, f⟩
  | Sum.inr f => ⟨b, a, f⟩
def retractBasisElement {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (z : K) : K :=
  subsetBasisHom B Y (basisRetraction Y (B.repr z))
end MarshallHall


