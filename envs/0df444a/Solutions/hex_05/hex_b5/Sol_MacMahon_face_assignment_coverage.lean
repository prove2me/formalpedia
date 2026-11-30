-- Prove2me | solution 1 for MacMahon.face_assignment_coverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:58:38.068707+00:00
-- url     : https://prove2.me/submissions/7b414bfc-e62c-46d3-9a53-56c83cfdb439

module
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Definitions.hex_e9.hex_7b.Def_MacMahon_Submission
public import Theorems.hex_01.hex_0b.Thm_MacMahon_all_colourings


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution (f : Fin 6 → Fin 7) (hi : Function.Injective f)
    (hn : ∀ d, f d ≠ 0) :
    ∃ i j : Label, i ≠ j ∧ ∃ r : Fin 24,
      ∀ d : Fin 6, f d = faceColours i j (rotations r d) := by
  let g : Fin 6 → NonzeroColour := fun d => ⟨f d, hn d⟩
  have hg : Function.Injective g := by
    intro d e h
    exact hi (congrArg Subtype.val h)
  let e : Colouring := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, Fintype.card_congr colourEquiv⟩)
  obtain ⟨⟨⟨⟨i,j⟩,hij⟩,r⟩,he⟩ := all_colourings.2 e
  refine ⟨i,j,hij,r,?_⟩
  intro d
  exact (congrArg (fun x : Colouring => (x d).val) he).symm
end MacMahon
