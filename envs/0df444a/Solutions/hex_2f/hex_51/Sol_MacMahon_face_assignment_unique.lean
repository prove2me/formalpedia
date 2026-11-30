-- Prove2me | solution 1 for MacMahon.face_assignment_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:58:34.163265+00:00
-- url     : https://prove2.me/submissions/3e233a5c-f215-4b2b-bab8-766ad599c9d4

module
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Definitions.hex_e9.hex_7b.Def_MacMahon_Submission
public import Theorems.hex_e9.hex_9a.Thm_MacMahon_orientedColouring_injective


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution (i j : Label) (hij : i ≠ j)
    (u v : Label) (huv : u ≠ v) (r s : Fin 24)
    (hf : ∀ d : Fin 6, faceColours i j (rotations r d) = faceColours u v (rotations s d)) :
    i = u ∧ j = v ∧ r = s := by
  have he : orientedColouring (⟨(i,j),hij⟩,r) = orientedColouring (⟨(u,v),huv⟩,s) := by
    ext d
    exact congrArg Fin.val (hf d)
  have hp := orientedColouring_injective he
  have hq := congrArg (fun x : Variety × Fin 24 => x.1.val) hp
  exact ⟨congrArg Prod.fst hq, congrArg Prod.snd hq, congrArg Prod.snd hp⟩
end MacMahon
