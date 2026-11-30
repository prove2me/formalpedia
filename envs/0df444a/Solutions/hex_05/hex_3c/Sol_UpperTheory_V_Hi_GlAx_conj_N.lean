-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.conj_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:34.783099+00:00
-- url     : https://prove2.me/submissions/e46a59f0-fa8a-436d-8123-8395ced1204a

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_5d.hex_22.Thm_UpperTheory_V_Hi_GlAx_conj_up
import Theorems.hex_f7.hex_2e.Thm_UpperTheory_V_Hi_GlAx_up_sub_one
import Theorems.hex_5c.hex_57.Thm_UpperTheory_V_Hi_GlAx_mem_KO
import Theorems.hex_20.hex_9e.Thm_UpperTheory_V_Hi_GlAx_conj_Kc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {t : Fin n → kˣ} {a : Fin n → ℤ} (ht : ∀ i, valuation k (t i : k) = uniformizer k ^ a i)
    (ha : Antitone a) {x : GL (Fin n) k} (hx : x ∈ (glData k n).N) :
    diagT k (Fin n) t * x * (diagT k (Fin n) t)⁻¹ ∈ (glData k n).N :=
  ⟨conj_up t hx.1, mem_KO.2 (conj_Kc hx.1 (mem_KO.1 hx.2) t a ht fun i j =>
    (le_total j i).imp (fun h _ hx => up_sub_one hx h) fun h => by have := ha h; omega)⟩
end UpperTheory.V.Hi.GlAx
