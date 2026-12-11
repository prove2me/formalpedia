-- Prove2me | Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
-- name    : StableMatching_Lattice_Distributive
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:51:37.370784+00:00
-- url     : https://prove2.me/theorems/c539281c-b0ed-5135-9842-c0270816c3d1
-- title:
--   The distributive stable matching lattice
-- statement:
--   Proves inf_sup_distrib for the existing stable matching operations and supplies the stableMatchingDistribLattice instance. It packages the lattice as distributive for the finite-lattice representation.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Distributive.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Distributive.lean#L7-L24, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Lattice/Distributive.lean#L34-L36
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Lattice

theorem inf_sup_distrib
    {smp : SMP n}
    (M₁ M₂ M₃ : StableMatching smp) :
    M₁ ⊓ (M₂ ⊔ M₃) = (M₁ ⊓ M₂) ⊔ (M₁ ⊓ M₃) := by
  apply StableMatching.ext_partnerOfMan
  intro m
  apply manRank_injective m
  have hInf (P Q : StableMatching smp) :
      manRank m ((P ⊓ Q).matching.partnerOfMan m) =
        min (manRank m (P.matching.partnerOfMan m)) (manRank m (Q.matching.partnerOfMan m)) := by
    rw [inf_partnerOfMan, menBetterPartner, apply_ite (manRank m)]
    simp only [Man.Prefers, min_def', ← not_le, ite_not]
  have hSup (P Q : StableMatching smp) :
      manRank m ((P ⊔ Q).matching.partnerOfMan m) =
        max (manRank m (P.matching.partnerOfMan m)) (manRank m (Q.matching.partnerOfMan m)) := by
    rw [sup_partnerOfMan, menWorsePartner, apply_ite (manRank m)]
    simp only [Man.Prefers, max_def', ← not_le, ite_not]
  simp only [hInf, hSup, min_max_distrib_left]

instance stableMatchingDistribLattice :
    DistribLattice (StableMatching smp) :=
  DistribLattice.ofInfSupLe (fun M₁ M₂ M₃ => (inf_sup_distrib M₁ M₂ M₃).le)

end Lattice

end SMP

end StableMatching


