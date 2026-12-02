-- Prove2me | solution 1 for MarshallHall.retractBasisElement_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:09:03.82863+00:00
-- url     : https://prove2.me/submissions/d2393672-380c-454d-a0cf-72099b3ddec2

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
namespace MarshallHall
theorem _root_.solution {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (z w : K) :
    retractBasisElement B Y (z * w) =
      retractBasisElement B Y z * retractBasisElement B Y w := by
  unfold retractBasisElement
  rw [B.repr.map_mul, (basisRetraction Y).map_mul,
    (subsetBasisHom B Y).map_mul]
  rfl
end MarshallHall
