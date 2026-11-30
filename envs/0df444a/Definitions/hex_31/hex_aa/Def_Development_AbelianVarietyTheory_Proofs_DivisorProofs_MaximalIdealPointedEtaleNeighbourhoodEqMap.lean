-- Prove2me | Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:43:30.030181+00:00
-- url     : https://prove2.me/theorems/31aa1f74-644e-5620-be30-11cb0b52a8ef
-- title:
--   Maximal Ideal Pointed Etale Neighbourhood Eq Map
-- statement:
--   Definitions and structural lemmas for Maximal Ideal Pointed Etale Neighbourhood Eq Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealPointedEtaleNeighbourhoodEqMap.lean

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
namespace GlobalTheory.Henselisation.EtNbhd
instance isLocalHom_algebraMap_B {R : Type} [CommRing R] [IsLocalRing R] (i : EtNbhd R) :
    IsLocalHom (algebraMap R i.B) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal R := hna
  have hq : algebraMap R i.A a ∈ i.q := by
    show i.pt (algebraMap R i.A a) = 0
    rw [AlgHom.commutes]
    exact (residue_eq_zero_iff a).2 hm
  have : algebraMap R i.B a ∈ maximalIdeal i.B := by
    rw [IsScalarTower.algebraMap_apply R i.A i.B]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff i.B i.q _).2 hq
  exact this ha
end GlobalTheory.Henselisation.EtNbhd


