-- Prove2me | solution 1 for UpperTheory.FiniteGenerationAndTorsion.hglFG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:08.240597+00:00
-- url     : https://prove2.me/submissions/4ff6b7b9-86cf-42ae-9731-ee5540f448fa

import Definitions.hex_8f.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_TensTorsion
import Definitions.hex_71.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Assembly
import Definitions.hex_95.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_HglFGOf
import Theorems.hex_bd.hex_dd.Thm_UpperTheory_V_KH_Chain_face_smul
import Theorems.hex_16.hex_14.Thm_UpperTheory_V_KT_Sx_face_smul
import Theorems.hex_fa.hex_4f.Thm_UpperTheory_V_KT_orb
import Theorems.hex_e4.hex_20.Thm_UpperTheory_V_KT_orbBound_mono
import Theorems.hex_07.hex_f7.Thm_UpperTheory_V_KT_stab
import Theorems.hex_d1.hex_cc.Thm_UpperTheory_V_KT_sx_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField
open UpperTheory UpperTheory.FiniteGenerationAndTorsion
open UpperTheory.V UpperTheory.V.KH
namespace UpperTheory.FiniteGenerationAndTorsion
theorem _root_.solution (h : FgShift) : HglFG := by
  intro L _ _ hL N m
  have := hL
  let C := faceCx (KT.Gm L N) (KT.Sx L N) (KT.Sx.face L N) KT.Sx.face_smul
  have hx := KT.sx_exact L N m
  exact h (KT.Gm L N) (KT.orbBound L N m) (3 ^ (KT.dd L N * N)) m (KT.Sx L N)
    (fun p => Rep.ofHom ⟨C.d p, fun g => LinearMap.ext fun f => C.d_equiv p g f⟩)
    (Rep.trivial ℤ (KT.Gm L N) ℤ)
    (Rep.ofHom ⟨C.ε, fun g => LinearMap.ext fun f => C.ε_equiv g f⟩)
    (Nat.one_le_pow _ _ (by norm_num)) hx.1 hx.2.1 hx.2.2
    (fun p hp => ⟨(KT.orb L N p).1, (KT.orb L N p).2.trans (KT.orbBound_mono L N hp)⟩)
    (fun p _ => KT.stab L N p)
end UpperTheory.FiniteGenerationAndTorsion
