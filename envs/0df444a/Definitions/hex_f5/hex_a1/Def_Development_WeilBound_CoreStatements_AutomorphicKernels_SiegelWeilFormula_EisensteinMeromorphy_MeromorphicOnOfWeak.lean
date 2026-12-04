-- Prove2me | Definitions.hex_f5.hex_a1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_MeromorphicOnOfWeak
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_MeromorphicOnOfWeak
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:05:50.196369+00:00
-- url     : https://prove2.me/theorems/f5a15bd5-b1db-53bd-b25d-14da63a64bb7
-- title:
--   Meromorphic On Of Weak
-- statement:
--   Definitions and structural lemmas for Meromorphic On Of Weak, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/MeromorphicOnOfWeak.lean

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.SiegelWeilFormula
open GlobalTheory.Cont
namespace PositivityTheory.SiegelWeilFormula.Khead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
def basis2 {B : Base F E} (h : B.IsGood σ) : Module.Basis (Fin 2) F E :=
  have h2 : Module.finrank F E = 2 := h.cm.2.2.1
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  Module.finBasisOfFinrankEq F E h2
def evAt (x : G2 σ Y) : modFun σ Y →ₗ[ℂ] ℂ := (LinearMap.proj x).comp (modFun σ Y).subtype
def mkSD {B : Base F E} {m : ℕ} {A : Spc F E m} {r s r' s' : ℕ} {χ : Chr F E} {κ : Type} [Fintype κ]
    {dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F A.J) (dbl (incM F Y.J))) κ}
    {om : G2 σ Y →* Module.End ℂ ((κ → AF F) → ℂ)} {S : UA σ A.J →* Module.End ℂ ((κ → AF F) → ℂ)}
    {l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ} {b : GL (Fin n ⊕ Fin n) E} {K : Subgroup (G2 σ Y)} {a : G2 σ Y → ℝ}
    {μ : Measure (UA σ A.J)} {D : Set (UA σ A.J)} {Φ : (κ → AF F) → ℂ}
    (H : Std (σ := σ) B A Y r s r' s' χ κ dd om S l b K a μ D Φ) : SD σ where
  B := B
  m := m
  n := n
  A := A
  Y := Y
  r := r
  s := s
  χ := χ
  κ := κ
  dd := dd
  om := om
  S := S
  l := l
  b := b
  K := K
  a := a
  μ := μ
  D := D
  bs := basis2 H.good
  ok := ⟨H.good, H.hm, H.hn, H.aniso, H.sign.imp (fun h => ⟨h.1, h.2.skew⟩) (fun h => ⟨h.1, h.2.herm⟩), H.hecke, H.res, H.dbl,
    H.frame, H.stdK, H.hgt, H.haar, H.dom⟩
end PositivityTheory.SiegelWeilFormula.Khead


