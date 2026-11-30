-- Prove2me | solution 1 for AlonTarsi.card_edgeSet_le_of_isPlanar_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:29:48.260439+00:00
-- url     : https://prove2.me/submissions/56ee4ea6-1ff5-4fe1-b74c-bbe1b8cbab4e

module
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Definitions.hex_b9.hex_22.Def_AlonTarsiLib_PlanarSparse
public import Theorems.hex_93.hex_c7.Thm_AlonTarsi_four_le_card_face_of_two_le
public import Theorems.hex_a0.hex_a4.Thm_AlonTarsi_cycleCount_le_card_nonisolated
public import Theorems.hex_ff.hex_71.Thm_LeanPool_K5MinorFreeChoosability_PlaneMap_euler
public import Theorems.hex_60.hex_68.Thm_LeanPool_K5MinorFreeChoosability_card_dart_eq_two_mul
public import Theorems.hex_61.hex_e7.Thm_LeanPool_K5MinorFreeChoosability_card_edgeSet_eq_cycleCount
public import Theorems.hex_f0.hex_fd.Thm_LeanPool_K5MinorFreeChoosability_mul_numClasses_le


set_option autoImplicit true
@[expose] public section
public section
open Finset Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
open AlonTarsi
variable {V : Type*}
namespace AlonTarsi
theorem _root_.solution [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hP : IsPlanar H) (side : V → Bool)
    (hside : ∀ u v, H.Adj u v → side u ≠ side v)
    (hdeg : ∀ v u, H.Adj v u → 2 ≤ Nat.card {w // H.Adj v w}) :
    Nat.card H.edgeSet ≤ 2 * #{v | ∃ u, H.Adj v u} := by
  obtain ⟨M⟩ := hP
  have he := M.euler
  have hV := cycleCount_le_card_nonisolated M.isRotationSystem
  have hF : 4 * cycleCount (M.rot * dartSymm H) ≤ Nat.card H.Dart :=
    mul_numClasses_le _ 4 fun d => four_le_card_face_of_two_le M.isRotationSystem hdeg side
      hside d
  have h2 := card_dart_eq_two_mul H
  have hE := card_edgeSet_eq_cycleCount H
  unfold PlaneMap.numFaces PlaneMap.facePerm at he
  omega
end AlonTarsi
