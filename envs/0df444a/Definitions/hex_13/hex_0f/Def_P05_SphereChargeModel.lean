-- Prove2me | Definitions.hex_13.hex_0f.Def_P05_SphereChargeModel
-- name    : P05_SphereChargeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T03:48:39.209031+00:00
-- url     : https://prove2.me/theorems/130fe9e8-5e60-507e-a55c-f2e24378b766
-- title:
--   Integer sphere-moment charging bounds
-- statement:
--   For integers q,M,a,b,G, the model states the moment identity G = (6-q)*M - (4*q+6)*a - (2*q+4)*b and the isolated-row inequality G >= 2*M - 4*(a+b), yielding the charging inequality (4-q)*M >= (4*q+2)*a + 2*q*b. It also states the corresponding no-large-alphabet and q=4 equality consequences.
-- source:
--   P13 workbench A/P05-index-two-sphere-charge-20261208T123300Z/Proof.lean and README.md; original P05 event P05-20261208T122900Z. Only the arithmetic bridge is proved; sphere-moment double counting, the isolated-row bound, shortening, the seven-column construction, and OWF/PRG claims are not formalized.

namespace P05Sphere

def Statement : Prop :=
  (∀ q M a b G : Int,
    G = (6 - q) * M - (4 * q + 6) * a - (2 * q + 4) * b →
    G ≥ 2 * M - 4 * (a + b) →
    (4 - q) * M ≥ (4 * q + 2) * a + 2 * q * b) ∧
  (∀ q M a b : Int,
    q ≥ 5 → M > 0 → a ≥ 0 → b ≥ 0 →
    (4 - q) * M ≥ (4 * q + 2) * a + 2 * q * b → False) ∧
  (∀ M a b : Int,
    a ≥ 0 → b ≥ 0 →
    (4 - 4) * M ≥ (4 * 4 + 2) * a + 2 * 4 * b → a = 0 ∧ b = 0)

end P05Sphere


