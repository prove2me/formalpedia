-- Prove2me | Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:35:14.5948+00:00
-- url     : https://prove2.me/theorems/d8af70ba-8bd3-5731-8e37-ad2cd29c3b89
-- title:
--   Normal Form Order Zero Of Parts
-- statement:
--   Definitions and structural lemmas for Normal Form Order Zero Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
noncomputable section
open Matrix Finset
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section MulZ
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
theorem mulZ_eq (f : ℂ → ℂ) {Φ : Fn k r (Wq →L[ℂ] Wp)} (hΦ : Φ ∈ RadSp k r z z' π π') :
    mulZ k r z z' f Φ = fun c g => f (zetaL k r z z' (Fin.last r) g) • Φ c g := by
  funext c g
  simp only [mulZ]
  by_cases hx : (c, g) ∈ DomR k r z z'
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hΦ.1 (c, g) hx, smul_zero]
theorem mulZ_mem {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {ζ | Tz k r z * Tz k r z' < Complex.normSq ζ})
    {Φ : Fn k r (Wq →L[ℂ] Wp)} (hΦ : Φ ∈ RadSp k r z z' π π') : mulZ k r z z' f Φ ∈ RadSp k r z z' π π' := by
  rw [mulZ_eq f hΦ]
  refine Qx5.smul_mem (a := fun x => f (zetaL k r z z' (Fin.last r) x.2)) ?_
    (fun x _ h hh h' hh' => by simp only [Qx5.zeta_inv hh hh']) hΦ
  refine hf.comp ((Qx5.zetaL_contDiff k r z z' (Fin.last r)).comp contDiff_snd).contDiffOn ?_
  intro x hx
  have h2 : 0 < GGl k r z z' x.2 := hx.2
  unfold GGl at h2
  show Tz k r z * Tz k r z' < Complex.normSq (zetaL k r z z' (Fin.last r) x.2)
  linarith
theorem mulZ_lin (f : ℂ → ℂ) (Φ Ψ : Fn k r (Wq →L[ℂ] Wp)) (s : ℂ) :
    mulZ k r z z' f (Φ + s • Ψ) = mulZ k r z z' f Φ + s • mulZ k r z z' f Ψ := by
  funext c g
  simp only [mulZ, Pi.add_apply, Pi.smul_apply]
  by_cases hx : (c, g) ∈ DomR k r z z'
  · simp only [Set.indicator_of_mem hx, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm]
  · simp [Set.indicator_of_notMem hx]
def mulZEnd {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {ζ | Tz k r z * Tz k r z' < Complex.normSq ζ}) :
    Module.End ℂ (RadSp k r z z' π π') :=
  Qx5.mkEnd _ (mulZ k r z z' f) (fun _ h => mulZ_mem hf h) (fun x _ y _ s => mulZ_lin f x y s)
end MulZ
section Wirt
variable {U : Set ℂ}
def wd : List Bool → (ℂ → ℂ) → ℂ → ℂ
  | [], f => f
  | b :: w, f => if b then dZb (wd w f) else dZ (wd w f)
def wn (j l : ℕ) (f : ℂ → ℂ) : ℂ → ℂ := dZ^[j] (dZb^[l] f)
end Wirt
end Formalism.FourierDecayAlt.P.NFx4
end
end
section
noncomputable section
open Matrix Finset
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
section Jet
variable {U : Set ℂ}
def mono (ζ0 : ℂ) (j l : ℕ) (w : ℂ) : ℂ := (w - ζ0) ^ j * (star w - star ζ0) ^ l
def JetT {E : Type*} [AddCommGroup E] [Module ℂ E] (U : Set ℂ) (ζ0 : ℂ) (Λ : (ℂ → ℂ) → E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → List Bool) (e : ι → E),
    ∀ f, ContDiffOn ℝ ∞ f U → Λ f = ∑ i, wd (w i) f ζ0 • e i
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}
end Jet
end Formalism.FourierDecayAlt.P.NFx4
end
end
section
noncomputable section
open Matrix Finset
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Op
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
open Classical in

def MF (hD : IsOpen D) (f : ℂ → ℂ) : Module.End ℂ (VS k r i D E) :=
  if h : SmoothLev k r i D (fun g => f (zetaL k r z z' i g)) then Mh hD _ h else 0
def Exp (hD : IsOpen D) (U : Set ℂ) (T : Module.End ℂ (VS k r i D E)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → List Bool) (Tw : ι → Module.End ℂ (VS k r i D E)),
    ∀ f, ContDiffOn ℝ ∞ f U → T * MF z z' hD f = ∑ j, MF z z' hD (wd (w j) f) * Tw j
end Op
end Formalism.FourierDecayAlt.P.NFx4
end
end
section
noncomputable section
open Matrix Finset
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Peel
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  (z z' : Fin (2 * r + k + 1) → ℂ)
variable (hD : IsOpen D) {h : Mx k r → E} (hh : SmoothLev k r i D h) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) (Y : ℂ)
include hD hh hg
end Peel
section Main
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
end Main
end Formalism.FourierDecayAlt.P.NFx4
end
end
section
noncomputable section
open Matrix Finset
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Act
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Act
end Formalism.FourierDecayAlt.P.NFx4
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
end Formalism.FourierDecayAlt.P
end
end
section
open Matrix Finset
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section Pair
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def fstA (V : Type) [AddCommGroup V] [Module ℂ V] : Q.Pr V →ₐ[ℂ] Module.End ℂ V where
  toFun a := a.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
end Pair
section RingLem
variable {R : Type} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [NoZeroSMulDivisors ℂ R]
end RingLem
section Blocks
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
noncomputable def Pj (ρ : M.Ty P) : A := d.κ fun ρ' => if ρ' = ρ then 1 else 0
variable {d}
end Blocks
end Formalism.FourierDecayAlt.P.NFx4.NO
namespace Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section RingFin
end RingFin
section Act
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
end Act
end Formalism.FourierDecayAlt.P.NFx4.NO
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
section
open Matrix Finset
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par}
def Off (δ : ℕ → ℤ) (ρ σ : M.Ty P) : Prop := ∀ i : Fin (P.k - 1), ((σ i : ℕ) : ℤ) = ((ρ i : ℕ) : ℤ) + δ ((i : ℕ) + 1)
def ee (l : ℕ) : ℕ → ℤ := fun m => if m = l then 1 else 0
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
def dl (ρ : M.Ty P) : M.Ty P → ℂ := fun σ => if σ = ρ then 1 else 0
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A)
def Pj (ρ : M.Ty P) : A := κ (dl ρ)
def Supp (δ : ℕ → ℤ) (X : A) : Prop := ∀ ρ σ : M.Ty P, ¬ Off δ ρ σ → Pj κ σ * X * Pj κ ρ = 0
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
structure Hyp (d : Q.NFData P A) : Prop where
  kstar : ∀ f : M.Ty P → ℂ, star (d.κ f) = d.κ (fun ρ => star (f ρ))
  kc : ∀ f : M.Ty P → ℂ, Commute (d.κ f) d.L.nab ∧ Commute (d.κ f) d.L.nabs ∧ Commute (d.κ f) d.L.ζ ∧
    Commute (d.κ f) d.L.ζb ∧ Commute (d.κ f) d.L.GG ∧ Commute (d.κ f) d.L.GGi
  rai : ∀ l (f g : M.Ty P → ℂ), (∀ ρ ρ', M.Up P l ρ ρ' → g ρ' = f ρ) → d.κ g * d.SS l = d.SS l * d.κ f
  nrm : ∀ l ∈ Icc 1 (P.k - 1), star (d.SS l) * d.SS l = d.κ fun ρ => ((M.Nrm P l ρ : ℝ) : ℂ)
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
section Mixed
variable {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
  {ρ σ : M.Ty P} (hσ : Off (ee j + -ee l) ρ σ)
include hl hj hjl hσ
end Mixed
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
section Comm
variable {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
  {ρ ρ'' : M.Ty P} (hσ : Off (ee l + ee j) ρ ρ'')
include hl hj hjl hσ
end Comm
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
section Op
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)
end Op
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
def cdn (ρ : M.Ty P) (m : ℕ) (Y Y' : ℂ) : ℂ :=
  if h : ∃ τ, M.Up P m τ ρ then M.xEx P {m} h.choose Y * M.xEx P {m} h.choose Y' else 0
def Cf (ρ : M.Ty P) (u v : ℂ) : ℂ :=
  M.xC P ρ u * M.wC P ρ v - M.xC P ρ v * M.wC P ρ u -
    (u - v) * (∑ m ∈ Icc 1 (P.k - 1), M.xEx P {m} ρ u * M.xEx P {m} ρ v * ((M.Nrm P m ρ : ℝ) : ℂ) -
      ∑ m ∈ Icc 1 (P.k - 1), cdn ρ m v u * ((M.NrmDown P m ρ : ℝ) : ℂ))
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
section Model
variable (P : M.Par)
def dM (L : R.LevelData (M.A P) P.r) : Q.NFData P (M.A P) := ⟨L, M.kap P, M.SS P⟩
end Model
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
end
end Formalism.FourierDecayAlt.P.NFx4.SX
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


