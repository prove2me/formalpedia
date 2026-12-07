-- Prove2me | Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:41.712043+00:00
-- url     : https://prove2.me/theorems/64fa295b-8b68-57e6-a5f8-b143c243c1ab
-- title:
--   Theta Sub Sup
-- statement:
--   Definitions and structural lemmas for Theta Sub Sup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ThetaSubSup.lean

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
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
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
section Core
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
def Stab (S A : Submodule ℂ V) (U : Set H) (T : H → Module.End ℂ V) (P : Submodule ℂ V) : Prop :=
  A ≤ P ∧ P ≤ S ∧ ∀ h ∈ U, ∀ x ∈ P, T h x ∈ P
variable {S A : Submodule ℂ V} {U : Set H} {T : H → Module.End ℂ V}
end Core
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W} {v : Pl F}
  {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
end PositivityTheory.Sph
end


