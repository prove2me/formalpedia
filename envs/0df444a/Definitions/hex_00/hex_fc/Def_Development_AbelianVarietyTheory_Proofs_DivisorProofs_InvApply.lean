-- Prove2me | Definitions.hex_00.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:45:10.610005+00:00
-- url     : https://prove2.me/theorems/00fca50b-d4e0-5659-91d4-16128613f6ad
-- title:
--   Inv Apply
-- statement:
--   Definitions and structural lemmas for Inv Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvApply.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.PoleFactor
open IsDedekindDomain
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def unipR (x : Matrix (Fin n) (Fin 1) E) : Subgroup (HA R σ J) :=
  Subgroup.closure {g | let m : Matrix (Fin n) (Fin n) (R ⊗[F] E) := (HA.mat R σ J g).1 - 1
    m * x.map (inclR (F := F) R) = 0 ∧ (cT (σ : E →+* E) x * J).map (inclR (F := F) R) * m = 0 ∧
    ∀ z : Fin n → E, (cT (σ : E →+* E) x * J) *ᵥ z = 0 →
      ∃ c : Fin 1 → R ⊗[F] E, m *ᵥ (fun i => inclR (F := F) R (z i)) = x.map (inclR (F := F) R) *ᵥ c}
def vecR (x : Matrix (Fin n) (Fin 1) E) : Fin n → R ⊗[F] E := fun i => inclR (F := F) R (x i 0)
def invApply (u : HA R σ J) (y : Matrix (Fin n) (Fin 1) E) : Fin n → R ⊗[F] E :=
  ((HA.mat R σ J u)⁻¹ : GL (Fin n) (R ⊗[F] E)).1 *ᵥ vecR R y
open Formalism.UG (bc)
variable (F E) in

def latHt (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) (z : Fin n → Fv F v ⊗[F] E) : ℝ :=
  sInf {r : ℝ | ∃ l : (Fv F v ⊗[F] E)ˣ, (fun i => ((l⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) * z i) ∈ latLoc F L v ∧
    r = (GlobalTheory.Doubling.absEv F E v l : ℝ)}
variable (F E) in

def archHt (a : GL (Fin n) (AF F ⊗[F] E)) (w : InfinitePlace F) (z : Fin n → w.Completion ⊗[F] E) : ℝ :=
  ‖(∑ i, Algebra.norm w.Completion (((((bc (compInf F E w) a)⁻¹ : GL (Fin n) (w.Completion ⊗[F] E)) :
    Matrix (Fin n) (Fin n) (w.Completion ⊗[F] E)) *ᵥ z) i))‖
open Classical in

def haarFin (L : Submodule (𝓞 E) (Fin n → E)) (x : Matrix (Fin n) (Fin 1) E) (v : HeightOneSpectrum (𝓞 F)) :
    Measure (unipR (Fv F v) σ J x) :=
  if h : IsCompact (((stabLoc σ J L v).subgroupOf (unipR (Fv F v) σ J x)) : Set (unipR (Fv F v) σ J x)) ∧
      (interior (((stabLoc σ J L v).subgroupOf (unipR (Fv F v) σ J x)) : Set (unipR (Fv F v) σ J x))).Nonempty then
    Measure.haarMeasure ⟨⟨_, h.1⟩, h.2⟩
  else 0
open Classical in

def haarArch (x : Matrix (Fin n) (Fin 1) E) (w : InfinitePlace F) : Measure (unipR w.Completion σ J x) :=
  if h : Nonempty (TopologicalSpace.PositiveCompacts (unipR w.Completion σ J x)) then Measure.haarMeasure h.some else 0
def locInt (L : Submodule (𝓞 E) (Fin n → E)) (x y : Matrix (Fin n) (Fin 1) E) (v : HeightOneSpectrum (𝓞 F)) (t : ℝ) : ℝ :=
  ∫ u : unipR (Fv F v) σ J x, (latHt F E L v (vecR (Fv F v) x) / latHt F E L v (invApply (Fv F v) σ J u.1 y)) ^
    (t + ((n : ℝ) - 1) / 2) ∂haarFin σ J L x v
def archInt (a : GL (Fin n) (AF F ⊗[F] E)) (x y : Matrix (Fin n) (Fin 1) E) (w : InfinitePlace F) (t : ℝ) : ℝ :=
  ∫ u : unipR w.Completion σ J x, (archHt F E a w (vecR w.Completion x) / archHt F E a w (invApply w.Completion σ J u.1 y)) ^
    (t + ((n : ℝ) - 1) / 2) ∂haarArch σ J x w
end GlobalTheory.PoleFactor


