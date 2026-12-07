-- Prove2me | solution 2 for Formalism.UG.P.tjcosets_smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:37:30.957124+00:00
-- url     : https://prove2.me/submissions/d57487c5-5727-447c-a39f-a909aa761415

import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ad.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_TjcosetsFF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.UG Formalism.UG.P
variable {𝔽 : Type} [Field 𝔽]
theorem solution {m n : ℕ} (g : GL (Fin n) 𝔽) (w : TjcosetsFr m n 𝔽) (i : Fin m) :
    (g • w) i = (g : Matrix (Fin n) (Fin n) 𝔽) *ᵥ w i := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
