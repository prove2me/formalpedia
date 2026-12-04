-- Prove2me | Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:43:27.886072+00:00
-- url     : https://prove2.me/theorems/df4401d9-0fdd-508f-842b-0249809bd602
-- title:
--   Howe Defs
-- statement:
--   Definitions and structural lemmas for Howe Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/HoweDefs.lean

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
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
def LocData {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (om : Rep σ X W) (v : Pl F) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Valued L (WithZero (Multiplicative ℤ))) (_ : CompleteSpace L)
    (ϖ : L) (σL : L →+* L) (q : ℕ) (δ : L) (JS : GL (Fin n) L) (JT : GL (Fin d) L) (ψL : AddChar L ℂ)
    (ρL : Matrix (Fin d) (Fin n) L → Module.End ℂ (SB (Fin n × Fin d → Fv F v)))
    (ωL : Formalism.UG.UJ σL (JS : Matrix (Fin n) (Fin n) L) × Formalism.UG.UJ σL (JT : Matrix (Fin d) (Fin d) L) →*
      Module.End ℂ (SB (Fin n × Fin d → Fv F v)))
    (ιS : Formalism.UG.UJ σL (JS : Matrix (Fin n) (Fin n) L) →* UA σ X.J)
    (ιT : Formalism.UG.UJ σL (JT : Matrix (Fin d) (Fin d) L) →* UA σ W.J) (s : SB (Fin n × Fin d → Fv F v)),
    GlobalTheory.Hk3.LocPair ϖ σL q δ JS JT ψL ρL ωL ∧ s ≠ 0 ∧ GlobalTheory.Hk3.LocVac ρL s ∧
    Submodule.span ℂ (Set.range fun x => ρL x s) = ⊤ ∧ (s : (Fin n × Fin d → Fv F v) → ℂ) = M.vac v ∧
    (∀ g, ιS g ∈ UAt σ X (evFin F v)) ∧ (∀ h, ιT h ∈ UAt σ W (evFin F v)) ∧
    (∀ g : Formalism.UG.UJ σL (JS : Matrix (Fin n) (Fin n) L),
      (g : GL (Fin n) L) ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) → ιS g ∈ GlobalTheory.InertSph.KAt σ X v) ∧
    (∀ h : Formalism.UG.UJ σL (JT : Matrix (Fin d) (Fin d) L),
      (h : GL (Fin d) L) ∈ Formalism.UG.GLint (Fin d) (Formalism.UG.intL L) → ιT h ∈ GlobalTheory.InertSph.KAt σ W v) ∧
    ∀ g h (m : SB (Fin n × Fin d → Fv F v)) (φ₁ : (Fin n × Fin d → Fv F v) → ℂ), φ₁ ∈ SB (Fin n × Fin d → Fv F v) →
      (Acts (evFin F v) (om (ιS g, ιT h)) (m : (Fin n × Fin d → Fv F v) → ℂ) φ₁ ↔
        ((ωL (g, h) m : SB (Fin n × Fin d → Fv F v)) : (Fin n × Fin d → Fv F v) → ℂ) = φ₁)
end PositivityTheory.Sph
end


