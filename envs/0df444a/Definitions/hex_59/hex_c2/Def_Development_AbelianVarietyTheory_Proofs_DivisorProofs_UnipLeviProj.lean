-- Prove2me | Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeviProj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeviProj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:54:48.995486+00:00
-- url     : https://prove2.me/theorems/59c27d02-755b-53fa-96ed-098b1115dbaf
-- title:
--   Unip Levi Proj
-- statement:
--   Definitions and structural lemmas for Unip Levi Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipLeviProj.lean

import Mathlib
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
namespace GlobalTheory.WhitHered
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def unipLevi {c : ℕ} (m : Fin c → ℕ) : Subgroup (Levi k fun a => Fin (m a)) :=
  Subgroup.pi Set.univ fun a => unipB k (Fin (m a))
variable {k}
def unipLeviProj {c : ℕ} (m : Fin c → ℕ) (a : Fin c) : unipLevi k m →* unipB k (Fin (m a)) :=
  ((Pi.evalMonoidHom (fun b => GL (Fin (m b)) k) a).comp (unipLevi k m).subtype).codRestrict _
    fun u => u.2 a (Set.mem_univ a)
def whitLevi (ψ : AddChar k Circle) {c : ℕ} (m : Fin c → ℕ) : unipLevi k m →* ℂˣ :=
  ∏ a, (GlobalTheory.LocGL.whitChar ψ (m a)).comp (unipLeviProj m a)
variable {N c : ℕ} {m : Fin c → ℕ}
def blockColRank (e : (Σ a, Fin (m a)) ≃ Fin N) (g : GL (Fin N) k) (a : Fin c) (j : Fin N) : ℕ :=
  ((g : Matrix (Fin N) (Fin N) k).submatrix (fun i : {i : Fin N // a ≤ blk e i} => i.1)
    (fun j' : {j' : Fin N // j' ≤ j} => j'.1)).rank
def cellHt (e : (Σ a, Fin (m a)) ≃ Fin N) (g : GL (Fin N) k) : ℕ :=
  ∑ a, ∑ j, blockColRank e g a j
def cellHtMax (e : (Σ a, Fin (m a)) ≃ Fin N) : ℕ :=
  ∑ a : Fin c, ∑ j : Fin N, min (Fintype.card {i : Fin N // a ≤ blk e i}) ((j : ℕ) + 1)
end GlobalTheory.WhitHered
end


