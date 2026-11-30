-- Prove2me | Definitions.hex_4c.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightStabilizerMem
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RightStabilizerMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T19:26:43.349707+00:00
-- url     : https://prove2.me/theorems/4c86647c-4022-58e9-90f4-c46179d2c283
-- title:
--   Right Stabilizer Mem
-- statement:
--   Definitions and structural lemmas for Right Stabilizer Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightStabilizerMem.lean

import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
abbrev RR (k r : ℕ) (w : Equiv.Perm (Fin (r + 1))) : Type :=
  (Mt k r × ((C2.LPidx w → ℂ) × Mt k r)) × (Mt k r × ((G.UT (r + 1) → ℂ) × Mt k r))
section defs
variable (S : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r) (w : Equiv.Perm (Fin (r + 1)))
  (e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT (r + 1) → ℂ))
def Xi (x : C2.Lstidx w → ℂ) (q : RR k r w) : B.SS k r :=
  ((q.1.1, Matrix.of.symm (C2.tauM k r S.z (G.upper (e (x, q.1.2.1))) * Matrix.of q.1.2.2)),
   (q.2.1, Matrix.of.symm (C2.tauM k r S.z' (G.upper q.2.2.1) * Matrix.of q.2.2.2)))
def Xi0 (q : RR k r w) : B.SS k r :=
  ((q.1.1, Matrix.of.symm (C2.tauM k r S.z (lowP w q.1.2.1)ᴴ * Matrix.of q.1.2.2)),
   (q.2.1, Matrix.of.symm (C2.tauM k r S.z' (G.upper q.2.2.1) * Matrix.of q.2.2.2)))
def rhoX (x : C2.Lstidx w → ℂ) : B.Mat k r := Dx2.Rad.rhoF S γ w x
def rhoP (x : C2.Lstidx w → ℂ) : B.Mat k r := γ⁻¹ * (rhoX S γ w x)⁻¹ * γ
def m0L (x : C2.Lstidx w → ℂ) (y : C2.LPidx w → ℂ) : B.Mat k r :=
  (C2.tauM k r S.z (lowP w y)ᴴ)⁻¹ * (rhoX S γ w x)⁻¹ * C2.tauM k r S.z (G.upper (e (x, y)))
def m0R (x : C2.Lstidx w → ℂ) (u : G.UT (r + 1) → ℂ) : B.Mat k r :=
  (C2.tauM k r S.z' (C2.uMap k r S.z' (rhoP S γ w x) * G.upper u))⁻¹ * rhoP S γ w x * C2.tauM k r S.z' (G.upper u)
def Tx (x : C2.Lstidx w → ℂ) (q : RR k r w) : RR k r w :=
  ((q.1.1, (q.1.2.1, Matrix.of.symm (m0L S γ w e x q.1.2.1 * Matrix.of q.1.2.2))),
   (q.2.1, (utc (C2.uMap k r S.z' (rhoP S γ w x) * G.upper q.2.2.1),
     Matrix.of.symm (m0R S γ w x q.2.2.1 * Matrix.of q.2.2.2))))
def nuR (μ0 μ0' : Measure (Mt k r)) : Measure (RR k r w) :=
  (S.μW.prod ((volume : Measure (C2.LPidx w → ℂ)).prod μ0)).prod
    (S.μW'.prod ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0'))
def Tt (p : (C2.Lstidx w → ℂ) × RR k r w) : (C2.Lstidx w → ℂ) × RR k r w := (p.1, Tx S γ w e p.1 p.2)
end defs
section alg
variable (S : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) {w : Equiv.Perm (Fin (r + 1))}
  {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0) (hZw : Zhat k r S.z S.z' γ = C2.monoP w d)
  (hpos : 0 < Gf k r S.z S.z' γ)
  (e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT (r + 1) → ℂ))
  (he : ∀ p, G.upper (e p) = (lowS w p.1)ᴴ * (lowP w p.2)ᴴ)
end alg
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD


