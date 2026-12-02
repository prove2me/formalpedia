-- Prove2me | solution 1 for MarshallHall.basis_retraction_loop_of_subquiver_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:10:53.069461+00:00
-- url     : https://prove2.me/submissions/b7e7a141-dd70-4c33-b4e7-db663fe8e94e

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Theorems.hex_70.hex_59.Thm_MarshallHall_symPathHom_nil
import Theorems.hex_e0.hex_14.Thm_MarshallHall_forgetSubquiverPath_nil
import Theorems.hex_36.hex_a8.Thm_MarshallHall_forgetSubquiverPath_cons
import Theorems.hex_f8.hex_17.Thm_MarshallHall_retractBasisElement_one
import Theorems.hex_20.hex_2d.Thm_MarshallHall_retractBasisElement_mul
import Theorems.hex_64.hex_18.Thm_MarshallHall_retractBasisElement_inv
import Theorems.hex_3b.hex_e9.Thm_MarshallHall_loopOfHom_comp
import Theorems.hex_24.hex_15.Thm_MarshallHall_loopOfHom_inv
import Theorems.hex_df.hex_95.Thm_MarshallHall_basis_retraction_loop_of_edge
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


attribute [local simp] MarshallHall.symPathHom_nil
attribute [local simp] MarshallHall.forgetSubquiverPath_nil
attribute [local simp] MarshallHall.forgetSubquiverPath_cons

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
set_option backward.isDefEq.respectTransparency false
namespace MarshallHall
theorem _root_.solution
    {T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    [Arborescence T]
    (P : Set (Quiver.Total (IsFreeGroupoid.Generators G)))
    (Q : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G)))
    (hQ : ∀ {a b : Symmetrify (IsFreeGroupoid.Generators G)}
      (e : a ⟶ b), e ∈ Q a b → positiveEdgeOfSym e ∈ P)
    {a : Q} (p : @Path (WideSubquiver.toType
      (Symmetrify (IsFreeGroupoid.Generators G)) Q) Q.quiver
      (show Q from root T) a) :
    retractBasisElement (spanningTreeBasis T) (basisSupport (T := T) P)
        (IsFreeGroupoid.SpanningTree.loopOfHom T
          (symPathHom (forgetSubquiverPath p))) =
      IsFreeGroupoid.SpanningTree.loopOfHom T
        (symPathHom (forgetSubquiverPath p)) := by
  let B := spanningTreeBasis T
  let Y := basisSupport (T := T) P
  induction p with
  | nil =>
      rw [forgetSubquiverPath_nil, symPathHom_nil]
      rw [IsFreeGroupoid.SpanningTree.loopOfHom]
      simp only [Category.id_comp, IsIso.hom_inv_id]
      exact retractBasisElement_one B Y
  | cons p e ih =>
      rw [forgetSubquiverPath_cons]
      rw [symPathHom.eq_def, loopOfHom_comp]
      rcases e with ⟨e | e, heQ⟩
      · have heP : positiveEdgeOfSym (Sum.inl e) ∈ P :=
            hQ (Sum.inl e) heQ
        have heP' : ⟨_, _, e⟩ ∈ P := by
          simpa [positiveEdgeOfSym] using heP
        rw [retractBasisElement_mul,
          basis_retraction_loop_of_edge P e heP', ih]
      · have heP : positiveEdgeOfSym (Sum.inr e) ∈ P :=
            hQ (Sum.inr e) heQ
        have heP' : ⟨_, _, e⟩ ∈ P := by
          simpa [positiveEdgeOfSym] using heP
        dsimp only
        rw [retractBasisElement_mul, loopOfHom_inv (T := T),
          retractBasisElement_inv,
          basis_retraction_loop_of_edge P e heP', ih]
end MarshallHall
