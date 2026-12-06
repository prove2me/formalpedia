-- Prove2me | Definitions.hex_7e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImgSet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImgSet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:13:22.452529+00:00
-- url     : https://prove2.me/theorems/7e0955ff-1b2d-5be2-a84a-d318332b2db5
-- title:
--   Img Set
-- statement:
--   Definitions and structural lemmas for Img Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImgSet.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.ThK.CycGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def DecOn (B : Base F E) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (T : Finset (Pl F))
    (Ψ : (Fin n × Fin d → AF F) → ℂ) (m : ℕ) (f : Fin m → SInf F (Fin n × Fin d))
    (φ : Fin m → ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) : Prop :=
  (∀ j, f j ∈ M.Pol B.ψ B.emb ∧ (∀ v, φ j v ∈ SB _) ∧ ∀ v ∉ T, φ j v = M.vac v) ∧ Ψ = ∑ j, pure (f j) (φ j)
def imgOn {a a' : ℕ} (R : RealMaps F a a') (Rf : FinMaps F a a') (T : Finset (Pl F)) (m : ℕ)
    (f : Fin m → SInf F (Fin a' × Fin (a + a'))) (φ : Fin m → ∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ) :
    R.Pi ⊗[ℂ] (⨂[ℂ] v : T, Rf.Pi v) :=
  ∑ j, R.p' (f j) ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun v : T => Rf.p' v (φ j v))
def ImgSet {a a' : ℕ} (B : Base F E) (G : Geo σ a a') (R : RealMaps F a a') (Rf : FinMaps F a a') (T : Finset (Pl F))
    (S : Submodule ℂ ((Fin a' × Fin (a + a') → AF F) → ℂ)) : Set (R.Pi ⊗[ℂ] (⨂[ℂ] v : T, Rf.Pi v)) :=
  {x | ∃ Ψ ∈ S, ∃ (m : ℕ) (f : Fin m → SInf F (Fin a' × Fin (a + a'))) (φ : Fin m → ∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ),
    DecOn B G.M' T Ψ m f φ ∧ imgOn R Rf T m f φ = x}
end GlobalTheory.ThK.CycGen


