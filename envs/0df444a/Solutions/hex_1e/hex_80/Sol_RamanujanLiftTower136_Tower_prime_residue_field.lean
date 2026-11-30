-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.prime_residue_field
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:11:34.477137+00:00
-- url     : https://prove2.me/submissions/70074f97-d0ae-4bb7-9feb-f921e8c4cd33

import Definitions.hex_b8.hex_bb.Def_RLT136_LibE

namespace RamanujanLiftTower136.Tower.PF136
open RamanujanLiftTower136.Tower

theorem ker_redP (p : ℕ) (hp : admissible p) : RingHom.ker (redP p hp) = P p :=
  le_antisymm (fun x hx => mem_P_of p hp x hx) (P_le_ker p hp)

theorem redP_surj (p : ℕ) (hp : admissible p) : Function.Surjective (redP p hp) := by
  intro x
  haveI : NeZero p := ⟨hp.1.ne_zero⟩
  refine ⟨(x.val : OF), ?_⟩
  rw [map_natCast]; exact ZMod.natCast_zmod_val x

noncomputable def residueEquivP (p : ℕ) (hp : admissible p) : OF ⧸ P p ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_redP p hp).symm).trans
    (RingHom.quotientKerEquivOfSurjective (redP_surj p hp))

end RamanujanLiftTower136.Tower.PF136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ p : ℕ, admissible p →
      smallerRoot p < p ∧
      ((smallerRoot p : ZMod p) ^ 2 - (smallerRoot p : ZMod p) - 4 = 0) ∧
      (∃ φ : OF →+* ZMod p, Function.Surjective φ ∧ RingHom.ker φ = P p) ∧
      Nonempty (OF ⧸ P p ≃+* ZMod p) := fun p hp =>
  ⟨(smallerRoot_spec p hp).1, root_zmod p hp,
    ⟨redP p hp, RamanujanLiftTower136.Tower.PF136.redP_surj p hp,
      RamanujanLiftTower136.Tower.PF136.ker_redP p hp⟩,
    ⟨RamanujanLiftTower136.Tower.PF136.residueEquivP p hp⟩⟩
