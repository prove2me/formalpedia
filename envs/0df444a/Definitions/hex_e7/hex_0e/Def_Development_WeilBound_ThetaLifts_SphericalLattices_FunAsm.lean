-- Prove2me | Definitions.hex_e7.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAsm
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_FunAsm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:11:43.46069+00:00
-- url     : https://prove2.me/theorems/e70ef1db-4c6f-5d2d-81f8-484e275fb5c9
-- title:
--   Fun Asm
-- statement:
--   Definitions and structural lemmas for Fun Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAsm.lean

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_83.hex_20.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlMain
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
section Form
variable {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W} {v : Pl F}
  {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
def stabK (L : IsLocRep M ψ om v ω ρ) (φ : Fn F n d v) (hφ : φ ∈ SB _) : Subgroup (UA σ W.J) where
  carrier := {k | k ∈ KAt σ W v ∧ ω (1, k) φ = φ}
  one_mem' := ⟨(KSub σ W v).one_mem, L.one φ hφ⟩
  mul_mem' := fun {a b} ha hb => ⟨(KSub σ W v).mul_mem ha.1 hb.1, by rw [L.mulW ha.1.1 hb.1.1 hφ, hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨(KSub σ W v).inv_mem ha.1, by
    have e := L.mulW (inv_mem_UAt ha.1.1) ha.1.1 hφ
    rw [inv_mul_cancel, ha.2] at e
    rw [← e]
    exact L.one φ hφ⟩
end Form
end PositivityTheory.Sph
end


